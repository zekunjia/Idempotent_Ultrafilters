module

public import Idempotent_Ultrafilters.FcBridgeCall
public import Idempotent_Ultrafilters.FcIntoLambdaEquations
public import Idempotent_Ultrafilters.LambdaCommonNumbers
public import Idempotent_Ultrafilters.FcProgramSchemes

/-! # Preservation of the programs in every deciding chain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace IntoLambda
open Degree Ty
open scoped Lambda

noncomputable section

open Lambda.Henkin PRCode.Vocabulary
variable {C : Chain .recursion} (e : Assignment C.tower (context Γ))

def value (t : Term Γ N) : C.Num := C.val e (term t)

theorem value_succ (t : Term Γ N) : value e t.succ = C.succ (value e t) :=
  (Chain.holds_eq.mp (Chain.proof (e := e) (C := C) (succ_eq (H := []) t) (by simp))).trans
    (Chain.val_succ _)

theorem value_bit (t : Term Γ N) :
    value e (complementBit.atNum t) = C.programs.bar (value e t) := by
  classical
  refine (Chain.holds_eq.mp (Chain.proof (C := C) (e := e) (bit_eq (H := []) t) (by simp))).trans ?_
  erw [Chain.val_flip]
  change C.indicator (value e t ≠ C.zero) = _
  by_cases h : value e t = C.zero
  · rw [Chain.indicator,ite_eq_right (not_not.mpr h),h]
    exact C.programs.bar_zero.symm
  rw [Chain.indicator,ite_eq_left h]
  exact ((C.programs_arithmetic.bar_iff _).mpr h).symm

theorem value_gate (x y : Term Γ N) [DecidableEq C.Num] :
    value e (gate.two x y) = if value e x = C.zero then C.zero else value e y := by
  unfold value
  rw [term_gate]
  split
  next h =>
    have p : Lambda.Bare [] (.imp (Lambda.Search.isZero (term x)) (.eq
        ((Lambda.Search.signal.app (term x)).app (term y)) .zero)) :=
      .intro (Lambda.Search.signal_first Lambda.first _)
    exact Chain.holds_eq.mp (Chain.holds_imp.mp (Chain.proof (C := C) (e := e) p
      (by simp)) (Chain.holds_eq.mpr h))
  next h =>
    have p : Lambda.Bare [] (.imp (Lambda.Search.isZero (term x)).neg (.eq
        ((Lambda.Search.signal.app (term x)).app (term y)) (term y))) :=
      .intro (Lambda.Search.signal_nonzero Lambda.first _)
    exact Chain.holds_eq.mp (Chain.holds_imp.mp (Chain.proof (C := C) (e := e) p
      (by simp)) (Chain.holds_neg.mpr (fun a => h (Chain.holds_eq.mp a))))

theorem value_unary {f : ℕ → ℕ} (h : Primrec f) (x : Term Γ N) :
    value e ((un f h).atNum x) = (machines.carrier C).unary h (value e x) := by
  by_cases a : f = Nat.succ
  · subst f
    rw [(machines.implements C).as_succ machines_ops.toCore]
    exact value_succ e x
  by_cases b : f = (fun i : ℕ => 1 - i)
  · subst f
    rw [(machines.implements C).as_bar machines_ops.toCore]
    exact value_bit e x
  change C.val e ((Lambda.Term.inject (context Γ) (unary f h)).app (term x)) = _
  erw [unary,ite_eq_right a,ite_eq_right b, Chain.val_app, Chain.val_inject]
  exact PRCode.compile_val (C := C) (machines.oneCode h) (PRCode.v1 (value e x))

theorem value_binary {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) (x y : Term Γ N) :
    value e ((bin f h).two x y) = (machines.carrier C).binary h (value e x) (value e y) := by
  classical
  by_cases a : f = (fun x y : ℕ => if x = 0 then 0 else y)
  · subst f
    exact (value_gate e x y).trans (gate_value C.programs_arithmetic h _ _).symm
  have b : Function.uncurry f ≠ gateValue := fun d =>
    a (congrArg Function.curry d)
  change C.val e (((Lambda.Term.inject (context Γ) (binary (Function.uncurry f) h)).app
    (term x)).app (term y)) = _
  erw [IntoLambda.binary,ite_eq_right b, Chain.val_app, Chain.val_app, Chain.val_inject]
  exact PRCode.compile_val (C := C) (machines.twoCode h) (PRCode.v2 (value e x) (value e y))

end
end IntoLambda

end Idempotent_Ultrafilters.Higher.Fc
