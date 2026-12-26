module

public import Idempotent_Ultrafilters.LambdaLowForce

/-! # Substitution and variable binding in the extensional interpretation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

variable {rules : ArithmeticRules}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Filter Henkin

variable {C : Diagram (logic rules)}

variable {e : Assignment C.tower Γ}

private theorem thread_ext (a b : Thread C.tower σ)
    (h : ∀ n, a.val n = b.val n) : a = b := by
  cases a
  cases b
  congr 1
  exact funext h

theorem eval_subst (e : Assignment C.tower Δ) (ρ : Subst Γ Δ) (x : Term Γ σ) :
    e.eval (x.subst ρ) = Assignment.eval (e.pull ρ) x := by
  exact thread_ext _ _ fun n => x.subst_subst ρ (e.atStage n)

theorem pull_lift (e : Assignment C.tower Δ) (ρ : Subst Γ Δ) (x : Thread C.tower σ) :
    @Eq (Assignment C.tower (σ::Γ)) (Assignment.pull (Assignment.cons x e) (Subst.lift ρ))
      (Assignment.cons x (e.pull ρ)) := by
  funext t v
  cases v with
  | zero => rfl
  | succ v =>
    refine thread_ext _ _ fun n => ?_
    change (ρ v).wk.subst (Assignment.atStage (Assignment.cons x e) n) =
      (ρ v).subst (e.atStage n)
    rw [Term.wk,Term.rename_subst]
    rfl

theorem force_subst (ρ : Subst Δ Γ) (p : Form Δ) :
    Force C e (p.subst ρ) ↔ Force C (e.pull ρ) p := by
  induction p generalizing Γ with
  | eq x y => rw [Form.subst,Force,Force,eval_subst,eval_subst]
  | bot => exact Iff.rfl
  | imp p q a b => exact imp_congr (a ρ) (b ρ)
  | and p q a b => exact and_congr (a ρ) (b ρ)
  | all t p a | ex t p a =>
    simp only [Form.subst,Force,a,pull_lift]

theorem force_inst (p : Form (σ::Γ)) (x : Term Γ σ) :
    Force C e (p.inst x) ↔ Force C (Assignment.cons (e.eval x) e) p := by
  rw [Form.inst,force_subst]
  have d : @Eq (Assignment C.tower (σ::Γ)) (e.pull (Subst.single x))
      (Assignment.cons (e.eval x) e) := by
    funext t v
    cases v <;> rfl
  rw [d]

theorem force_wk (p : Form Γ) (x : Thread C.tower σ) :
    Force C (Assignment.cons x e) p.wk ↔ Force C e p := by
  rw [Form.wk,force_subst]
  exact Iff.rfl

theorem eval_wk (t : Term Γ τ) (x : Thread C.tower σ) :
    Assignment.eval (Assignment.cons x e) t.wk = e.eval t := by
  rw [Term.wk_eq_subst,eval_subst]
  rfl

theorem force_equal (h : Related C e e) (x y : Term Γ σ) :
    Force C e (Equal σ x y) ↔ Link C σ (e.eval x) (e.eval y) := by
  induction σ generalizing Γ with
  | N => exact Iff.rfl
  | arr σ τ _ ih =>
    rw [Equal,Force]
    have d (a : Thread C.tower σ) (ha : Link C σ a a) :
        Force C (Assignment.cons a e)
          (Equal τ (x.wk.app (.var .zero)) (y.wk.app (.var .zero))) ↔
        Link C τ ((e.eval x).app a) ((e.eval y).app a) := by
      rw [ih (h.cons ha)]
      change Link C τ ((Assignment.eval (Assignment.cons a e) x.wk).app a)
        ((Assignment.eval (Assignment.cons a e) y.wk).app a) ↔ _
      rw [eval_wk,eval_wk]
    constructor
    · intro r
      rw [Link]
      intro i j a
      exact ((d i a.left).mp (r i a.left)).trans ((h.val y).app a)
    exact fun r i a => (d i a).mpr (r.app a)

end Idempotent_Ultrafilters.Higher.Lambda.Low
