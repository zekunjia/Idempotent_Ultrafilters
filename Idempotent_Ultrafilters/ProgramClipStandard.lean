module

public import Idempotent_Ultrafilters.ProgramClipLaws
public import Idempotent_Ultrafilters.ProgramArithmeticHistoryStd
public import Idempotent_Ultrafilters.SatClip

/-! # Exact standard interpretation of assignment restriction -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

open Internal

theorem std_termCount (i p : ℕ) : standard.termCount i p = (SatLang.termVars p).count i := by
  induction p using SatLang.term_induction with
  | v j =>
    rw [SatLang.termVars_var,SatLang.var,← std_pair,standard_arithmetic.termCount_pair]
    rw [List.count_singleton]; simp only [std_zero,std_one,ite_true,beq_iff_eq,eq_comm (a := j) (b := i)]
    split_ifs <;> rfl
  | s j a =>
    rw [SatLang.termVars_succ,SatLang.succ,← std_pair,standard_arithmetic.termCount_pair]
    simp [a]
  | a x y l r =>
    rw [SatLang.termVars_add,SatLang.add,← std_pair,standard_arithmetic.termCount_pair]
    simp [l,r]
  | m x y l r =>
    rw [SatLang.termVars_mul,SatLang.mul,← std_pair,standard_arithmetic.termCount_pair]
    simp [l,r]
  | z t k a b c d =>
    rw [SatLang.termVars_default t k a b c d,← std_pair,standard_arithmetic.termCount_pair]
    simp [a,b,c,d]

theorem std_freeCount (i p : ℕ) : standard.freeCount i p = (SatLang.vars p).count i := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    obtain ⟨k,t,rfl⟩ : ∃ k t, Nat.pair k t = p := ⟨_,_,Nat.pair_unpair p⟩
    rw [SatLang.vars_unfold,← std_pair,standard_arithmetic.freeCount_pair]
    simp only [std_plus,std_left,std_right,std_zero,std_num,std_termCount,std_pair,Nat.unpair_pair]
    by_cases z : k < 2
    · rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> simp
    have a := Jump.Prefix.operand t (k := k) (by omega)
    have lt : Nat.pair t.unpair.1 t.unpair.2 < Nat.pair k t := by rwa [Nat.pair_unpair]
    have l := (Nat.left_le_pair _ _).trans_lt lt
    have r := (Nat.right_le_pair _ _).trans_lt lt
    simp only [ite_eq_right (show k ≠ 0 by omega),ite_eq_right (show k ≠ 1 by omega),
      ite_eq_right z,ih _ a,ih _ l,ih _ r]
    by_cases e : i = t.unpair.1
    · have u : ((SatLang.vars t.unpair.2).filter fun j => decide (j ≠ t.unpair.1)).count i = 0 :=
        List.count_eq_zero.mpr (by simp [e])
      simp only [ite_eq_left e]
      split_ifs <;> simp only [u,List.count_append]
    have u := List.count_filter (l := SatLang.vars t.unpair.2)
      (p := fun j => decide (j ≠ t.unpair.1)) (a := i) (decide_eq_true e)
    simp only [ite_eq_right e]
    split_ifs <;> simp only [u,List.count_append]

theorem std_trimSize (p : ℕ) : standard.trimSize p = (SatLang.vars p).sum + 1 := by
  rw [standard.trimSize_eq,std_succ,std_weight,std_succ]
  have bound (i : ℕ) (u : i ∈ SatLang.vars p) : i < p + 1 := by
    apply Nat.lt_succ_of_le
    apply (std_le ..).mp
    apply standard_arithmetic.free_bound
    rw [std_freeCount,std_zero,ne_eq,List.count_eq_zero]
    exact not_not.mpr u
  rw [← sum_occurrences _ (p + 1) bound]
  simp only [← std_freeCount]
  rfl

theorem std_trim (p s : ℕ) : standard.trim p s = SatLang.clip p s := by
  rw [standard.trim_eq,std_build,std_trimSize,SatLang.clip,SatLang.pack]
  apply congrArg Encodable.encode
  apply List.map_congr_left
  intro i _
  rw [standard_arithmetic.trimField_eq,std_freeCount,std_entry,std_zero,List.count_eq_zero]
  split_ifs <;> rfl

end Idempotent_Ultrafilters.Higher.PRCode
