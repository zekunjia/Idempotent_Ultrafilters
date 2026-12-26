module

public import Idempotent_Ultrafilters.ProgramVector
public import Idempotent_Ultrafilters.LambdaBareTests

/-! # Evaluating programs on the internal numerical sort -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

noncomputable section

variable {C : Chain .recursion} {Γ : Ctx} {n : ℕ}

private theorem step_poly {x : Args C Γ → Fin n → C.Num}
    (hx : ∀ i, Poly C Γ (fun e => x e i)) (j : Fin (n + 2)) :
    Poly C (N::N::Γ) fun v =>
      (show Fin (n+2) → C.Num from Fin.cons v.1.2 (Fin.cons v.2 (x v.1.1))) j := by
  cases j using Fin.cases with
  | zero => exact Poly.last.wk
  | succ i =>
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_succ, Fin.cons_zero]; exact Poly.last
    | succ j => simp only [Fin.cons_succ]; exact (hx j).wk.wk

theorem Poly.program (p : PRCode n) {x : Args C Γ → Fin n → C.Num}
    (hx : ∀ i, Poly C Γ (fun e => x e i)) :
    Poly C Γ fun e => p.interpret C.zero C.succ C.loop (x e) := by
  induction p generalizing Γ with
  | zero => exact .const _
  | succ => exact (hx 0).succ
  | get i => exact hx i
  | comp f g ih jh =>
    exact ih (x := fun e i => (g i).interpret C.zero C.succ C.loop (x e)) fun i => jh i hx
  | prec f g ih jh =>
    refine Poly.loop
      (f := fun e i y => g.interpret C.zero C.succ C.loop
        (Fin.cons i (Fin.cons y (Fin.tail (x e)))))
      (ih (x := fun e => Fin.tail (x e)) fun i => hx i.succ) ?_ (hx 0)
    apply jh (Γ := N::N::Γ) (x := fun v => Fin.cons v.1.2 (Fin.cons v.2 (Fin.tail (x v.1.1))))
    exact step_poly (x := fun e => Fin.tail (x e)) fun i => hx i.succ

namespace Chain

/-- The iterator need only obey its step equation on the internal maps
arising from the step programs. -/
def programs (C : Chain .recursion) : PRCode.Model C.Num where
  zero := C.zero
  succ := C.succ
  run := PRCode.interpret C.zero C.succ C.loop
  run_zero _ := rfl
  run_succ _ := rfl
  run_get _ _ := rfl
  run_comp _ _ _ := rfl
  run_prec_zero _ _ _ := by simp only [PRCode.interpret, Fin.tail_cons, Fin.cons_zero, loop_zero]
  run_prec_succ f g i x := by
    simp only [PRCode.interpret, Fin.tail_cons, Fin.cons_zero]
    apply C.loop_succ
    apply Poly.program g (C := C) (Γ := [N,N]) (x := fun v => Fin.cons v.1.2 (Fin.cons v.2 x))
    exact step_poly (C := C) (Γ := []) (x := fun _ => x) fun j => .const _

theorem programs_poly {f : C.Num → C.Num} (h : C.programs.Computed f) :
    Poly C [N] fun e => f e.2 := by
  induction h with
  | id => exact .last
  | const a => exact .const a
  | @apply n p f _ ih =>
    exact Poly.program p (C := C) (Γ := [N]) (x := fun e i => f i e.2) ih

theorem programs_test {P : C.Num → Prop} (h : C.programs.Test P) :
    Checkable C [N] fun e => P e.2 := by
  induction h with
  | eq a b => exact (programs_poly a).eq (programs_poly b)
  | bot => exact .const _
  | imp _ _ ih jh => exact ih.imp jh
  | and _ _ ih jh => exact ih.and jh

theorem programs_arithmetic (C : Chain .recursion) : C.programs.Arithmetic where
  nonzero := C.succ_ne_zero
  injective := fun _ _ h => C.succ_inj h
  induct h := Checkable.induct (programs_test h)

end Chain

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
