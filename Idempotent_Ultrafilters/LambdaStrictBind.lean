module

public import Idempotent_Ultrafilters.LambdaStrictPull

/-! # Simultaneous substitution by arbitrary typed expressions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

def bind (ρ : Subst Γ Δ) (e : Store Δ Θ) : Store Γ Θ := fun v => run (ρ v) e

theorem bind_pull (ρ : Subst Γ Δ) (e : Store Δ Θ) (s : Subst Θ Ξ) :
    @bind _ _ _ ρ (pull e s) = @pull _ _ _ (bind ρ e) s := by
  funext σ v Ω t
  change eval (ρ v) (pull (pull e s) t) = eval (ρ v) (pull e (seq s t))
  rw [pull_seq]

theorem bind_push (ρ : Subst Γ Δ) (e : Store Δ Θ) (x : Family σ Θ) :
    @bind _ _ _ (Subst.lift ρ) (push e x) = @push _ _ _ (bind ρ e) x := by
  funext τ v
  cases v with
  | zero => exact run_var (push e x) .zero
  | succ v => exact run_wk (ρ v) e x

theorem bind_single (x : Term Γ σ) (e : Store Γ Δ) :
    @bind _ _ _ (Subst.single x) e = @push _ _ _ e (run x e) := by
  funext τ v
  cases v with
  | zero => rfl
  | succ v => exact run_var e v

theorem eval_subst (x : Term Γ σ) (ρ : Subst Γ Δ) (e : Store Δ Θ) :
    eval (x.subst ρ) e = eval x (bind ρ e) := by
  induction x generalizing Δ Θ with
  | zero | prim | bin => rfl
  | var v =>
    change eval (ρ v) e = eval (ρ v) (pull e Term.var)
    rw [pull_id]
  | succ _ ih => rw [Term.subst,eval,eval,ih]
  | app f x ih jh =>
    rw [Term.subst,eval,eval,ih]
    apply congrArg
    funext Ξ s
    rw [jh,bind_pull]
  | lam b ih =>
    rw [Term.subst,eval,eval]
    funext x
    rw [ih,bind_push]
  | recursor a f n ih jh kh =>
    rw [Term.subst,eval,eval,ih,kh]
    congr 1
    apply congrArg
    funext Ξ s
    rw [jh,bind_pull]

theorem eval_inst (b : Term (σ :: Γ) τ) (x : Term Γ σ) (e : Store Γ Δ) :
    eval (b.inst x) e = eval b (push e (run x e)) := by
  rw [Term.inst,eval_subst,bind_single]

end Idempotent_Ultrafilters.Higher.Lambda.Strict
