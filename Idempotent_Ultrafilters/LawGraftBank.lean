module

public import Idempotent_Ultrafilters.LawGraftTests

/-! # Well-foundedness and exact decoding of the grafted test bank -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Graft

open ForcingName Set Words
open scoped Classical

variable {N : Set V} {U : ℕ → Layout N} {j : ℕ → ℕ}

set_option synthInstance.maxSize 512

section

variable (U j)

theorem tests_founded : WellFounded (edge (code (tests U j))) := by
  let r := edge (code (tests U j))
  have inactive (i) (e : opcode (code (tests U j)) i = 0) : Acc r i :=
    .intro _ fun _ a => by have q := a.1; rw [e] at q; omega
  have special (i) (a : i = 0 ∨ ¬i = twice (i/2)) : Acc r i := by
    refine .intro _ ?_
    rintro _ ⟨_,m,rfl⟩
    have e : port (code (tests U j)) i m = 2 := by simp [port,code,tests,a]
    rw [e]
    exact inactive _ (label_op U j 0)
  have atGate (n k) : Acc r (gateAt U n k) := by
    induction k using (U n).tests.founded.induction with
    | h k ih =>
      rw [gateAt]
      split
      · apply special
        unfold ask twice
        omega
      · rename_i small
        refine .intro _ ?_
        rintro _ ⟨op,m,rfl⟩
        rw [gate_op,ite_eq_right small] at op
        have two : opcode (U n).tests.raw k = 2 := by omega
        rw [gate_port,ite_eq_left two]
        exact ih _ ⟨op,m,rfl⟩
  have regular (n l) : Acc r (row n l) := by
    cases l with
    | zero => exact inactive _ (label_op U j n)
    | succ k =>
      by_cases big : 3 ≤ opcode (U n).tests.raw k
      · exact inactive _ ((gate_op U j n k).trans (ite_eq_left big))
      · simpa only [gateAt,ite_eq_right big] using atGate n k
  constructor
  intro i
  by_cases a : i = 0 ∨ ¬i = twice (i/2)
  · exact special i a
  have hi : i ≠ 0 := fun x => a (.inl x)
  have e : i = twice (i/2) := by_contra fun x => a (.inr x)
  have f : i/2-1+1 = i/2 := by unfold twice at e; omega
  simpa only [row,Nat.pair_unpair,f,← e] using regular (i/2-1).unpair.1 (i/2-1).unpair.2

end

variable (h : TransitiveZF N) (a : Coded N U j)

noncomputable def bank : Program N :=
  ⟨tests U j,tests_mem h a,tests_founded U j,by simp [opcode,code,tests]⟩

theorem bank_raw : (bank h a).raw = code (tests U j) := rfl

theorem reads (n : ℕ) (z : Law.Sample) (k : ℕ) :
    (bank h a).reads (z.1,fun p => z.2 (p / 2)) (gateAt U n k) ↔
      (U n).tests.reads (z.1,fun p => z.2 (p / 2)) k := by
  induction k using (U n).tests.founded.induction with
  | h k ih =>
    rw [Program.reads_eq,Program.reads_eq (U n).tests,bank_raw,gateAt]
    split
    · rename_i big
      have eq : ask k / 2 = k / 2 := by unfold ask twice; omega
      simp [ask_op,eq,show opcode (U n).tests.raw k ≠ 0 by omega,
        show opcode (U n).tests.raw k ≠ 1 by omega,show opcode (U n).tests.raw k ≠ 2 by omega]
    · rename_i small
      rw [gate_op,ite_eq_right small]
      by_cases two : opcode (U n).tests.raw k = 2
      · simp only [two,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,ite_false,ite_true]
        apply not_congr
        apply exists_congr
        intro m
        rw [gate_port,ite_eq_left two]
        exact ih _ ⟨two.ge,m,rfl⟩
      · have eq : opcode (U n).tests.raw k = 0 ∨ opcode (U n).tests.raw k = 1 := by omega
        rcases eq with e|e <;> simp [e,gate_port]

theorem bank_test (i : ℕ) (z : Law.Sample) (m : ℕ) :
    (bank h a).test (row i 0) ((z.1,fun p => z.2 (p / 2)),m) =
    (U (block i)).test (index j i) (z,m) := by
  apply Bool.eq_iff_iff.mpr
  simp only [test,Program.test,bank_raw,label_port,control,decide_eq_true_eq]
  exact reads h a _ z _

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Graft
