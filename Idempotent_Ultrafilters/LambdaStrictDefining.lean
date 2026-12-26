module

public import Idempotent_Ultrafilters.LambdaStrictStep
public import Idempotent_Ultrafilters.LambdaStrictBind

/-! # Preservation of defining equations by strict evaluation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ Δ Θ : Ctx} {σ τ υ : Ty} {r : Subst Δ Θ} {e : Store Γ Δ} {d : Store Γ Θ}

private theorem eval_beta (b : Term (σ::Γ) τ) (x : Term Γ σ) (e : Store Γ Δ) :
    eval (b.lam.app x) e = eval (b.inst x) e :=
  (eval_inst b x e).symm

private theorem eval_app (f : Term Γ (σ ⇒ₜ τ)) (x : Term Γ σ) (e : Store Γ Δ) :
    eval (f.app x) e = eval f e (run x e) := rfl

private theorem eval_S (f : Term Γ (σ ⇒ₜ τ ⇒ₜ υ)) (g : Term Γ (σ ⇒ₜ τ))
    (x : Term Γ σ) (e : Store Γ Δ) :
    eval ((((Term.S σ τ υ).app f).app g).app x) e = eval ((f.app x).app (g.app x)) e := by
  rw [Term.S,eval_app,eval_app,eval_beta,Term.lam_inst,Term.subst,← eval_app,eval_beta,
    Term.lam_inst,← eval_app,eval_beta]
  change eval ((((f.wk.wk.subst (Subst.lift (Subst.single g))).inst x).app x).app
    ((g.wk.inst x).app x)) e = _
  rw [Term.drop_middle,Term.drop_wk,Term.drop_wk]

theorem Match.equation {x y : Term Γ σ} (h : Match r e d) (a : Map r)
    (q : Equation Γ x y .recursion) : Rel σ r (Strict.eval x e) (Strict.eval y d) := by
  cases q with
  | recZero x f =>
    have t := h.eval a x
    have z := Conv.start t.1 ((h.run f).steps a).source
    exact ⟨z.left,(z.subst a).trans t.2⟩
  | recStep x f i => exact h.recStep a x f i
  | beta b x =>
    rw [eval_beta]
    exact h.eval a _
  | @eta _ s t f =>
    intro i j hij
    change Rel t r
      (Strict.eval (f.wk (τ := s)) (Strict.push e i) (Strict.run (.var .zero) (Strict.push e i)))
      (Strict.eval f d j)
    rw [Term.wk,eval_rename,run_var]
    exact h.eval a f i j hij
  | K x _ => exact h.eval a _
  | S f g x =>
    rw [eval_S]
    exact h.eval a _

end Idempotent_Ultrafilters.Higher.Lambda.Strict
