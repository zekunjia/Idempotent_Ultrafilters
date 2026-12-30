module

public import Idempotent_Ultrafilters.WeakGraphCore
public import Idempotent_Ultrafilters.ArithmeticScopeGraph

/-! # Standard numerals are fixed by every program interpretation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

open Internal Scope

variable {C : Frame false} (d : Weak C)

theorem run_standard {n : ℕ} (p : PRCode n) (x : Fin n → ℕ) :
    d.M.run p (C.numeral ∘ x) = C.numeral (PRCode.standard.run p x) := by
  induction p with
  | zero => rw [d.M.run_zero,PRCode.standard.run_zero]; exact d.implements.zero.symm
  | get => rw [d.M.run_get,PRCode.standard.run_get]; rfl
  | succ =>
    rw [d.M.run_succ,PRCode.standard.run_succ,← d.implements.succ]
    rfl
  | comp p g ip ig =>
    rw [d.M.run_comp,PRCode.standard.run_comp]
    simp only [ig]
    exact ip _
  | @prec n f g hf hg =>
    have cons (a : ℕ) {m : ℕ} (b : Fin m → ℕ) :
        C.numeral ∘ (Fin.cons a b : Fin (m+1) → ℕ) = Fin.cons (C.numeral a) (C.numeral ∘ b) := by
      funext i; cases i using Fin.cases <;> simp
    rw [← Fin.cons_self_tail x]
    generalize x 0 = i
    induction i with
    | zero =>
      rw [cons,numeral_zero,d.implements.zero,d.M.run_prec_zero]
      exact (hf _).trans (congrArg C.numeral (PRCode.standard.run_prec_zero f g (Fin.tail x)).symm)
    | succ i ih =>
      rw [cons,numeral_succ,d.implements.succ,d.M.run_prec_succ,← cons,ih]
      rw [show i+1 = PRCode.standard.succ i from rfl,PRCode.standard.run_prec_succ]
      have u := hg (Fin.cons i (Fin.cons (PRCode.standard.run (.prec f g) (Fin.cons i (Fin.tail x))) (Fin.tail x)))
      rw [cons,cons] at u
      exact u

include d in
theorem numerals : ExactNumerals C where
  unary p n := by
    rw [d.implements.unary,← congrFun (d.V.std_unary p) n]
    have e : C.numeral ∘ PRCode.v1 n = PRCode.v1 (C.numeral n) := by
      funext i; fin_cases i; rfl
    have z := d.run_standard (d.V.oneCode p) (PRCode.v1 n)
    rw [e] at z
    exact z
  binary p m n := by
    rw [d.implements.binary,← congrFun (congrFun (d.V.std_binary p) m) n]
    have e : C.numeral ∘ PRCode.v2 m n = PRCode.v2 (C.numeral m) (C.numeral n) := by
      funext i; fin_cases i <;> rfl
    have z := d.run_standard (d.V.twoCode p) (PRCode.v2 m n)
    rw [e] at z
    exact z

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
