module

public import Idempotent_Ultrafilters.LambdaStrictEval

/-! # Transport of evaluations along renamings -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

theorem pull_id (e : Store Γ Δ) : @pull _ _ _ e Term.var = @e := by
  funext σ v Θ s
  rfl

theorem pull_seq (e : Store Γ Δ) (s : Subst Δ Θ) (t : Subst Θ Ξ) :
    @pull _ _ _ (pull e s) t = @pull _ _ _ e (seq s t) := by
  funext σ v Ω u
  change e v (seq s (seq t u)) = e v (seq (seq s t) u)
  rw [seq_assoc]

theorem pull_push (e : Store Γ Δ) (x : Family σ Δ) (s : Subst Δ Θ) :
    @pull _ _ _ (push e x) s = @push _ _ _ (pull e s) (move x s) := by
  funext τ v
  cases v <;> rfl

theorem eval_rename (x : Term Γ σ) (ρ : Ren Γ Δ) (d : Store Δ Θ) :
    eval (x.rename ρ) d = eval x (fun v => d (ρ v)) := by
  induction x generalizing Δ Θ with
  | zero | prim | bin | var => rfl
  | succ _ ih => rw [Term.rename,eval,eval,ih]
  | app f x ih jh =>
    rw [Term.rename,eval,eval,ih]
    apply congrArg
    funext Ξ s
    exact jh ρ (pull d s)
  | lam b ih =>
    rw [Term.rename,eval,eval]
    funext x
    rw [ih]
    apply congrArg
    funext τ v
    cases v <;> rfl
  | recursor a f n ih jh kh =>
    rw [Term.rename,eval,eval,ih,kh]
    congr 1
    apply congrArg
    funext Ξ s
    exact jh ρ (pull d s)

theorem run_wk (x : Term Γ τ) (e : Store Γ Δ) (f : Family σ Δ) :
    @run _ _ _ x.wk (push e f) = @run _ _ _ x e := by
  funext Θ s
  unfold run Term.wk
  rw [eval_rename]
  rfl

theorem run_var (e : Store Γ Δ) (v : Var Γ σ) :
    @run _ _ _ (.var v) e = @e _ v := by
  funext Θ s
  change e v (seq s Term.var) = e v s
  rw [seq_right]

end Idempotent_Ultrafilters.Higher.Lambda.Strict
