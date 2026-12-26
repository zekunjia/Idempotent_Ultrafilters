module

public import Idempotent_Ultrafilters.LambdaStrictSeed

/-! # Pairs of substitutions agreeing under evaluation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

theorem shift_seed (v : Var Γ σ) :
    @pull _ _ _ seed (shift (σ := τ)) _ v = @seed _ _ (.succ v) := by
  funext Δ t
  by_cases s : Small σ
  · rcases s with rfl|rfl|rfl <;> rfl
  change seed v (seq shift t) = seed (.succ v) t
  rw [seed_high s,seed_high s]

theorem run_later (x : Term Γ σ) (s : Subst Γ Δ) :
    @run _ _ _ x (pull seed s) = @move _ _ _ (run x seed) s := by
  funext Θ t
  change eval x (pull (pull seed s) t) = eval x (pull seed (seq s t))
  rw [pull_seq]

theorem run_raise (x : Term Γ σ) :
    @run _ _ _ (x.wk (τ := τ)) seed = @move _ _ _ (run x seed) shift := by
  rw [← run_later]
  funext Θ t
  unfold run Term.wk
  rw [eval_rename]
  apply congrArg
  funext υ v Ξ u
  exact congrFun (congrFun (shift_seed v).symm Ξ) (seq t u)

def Parallel (r s : Subst Γ Δ) : Prop := Map r ∧ Match r seed (bind s seed)

theorem Parallel.lift {r s : Subst Γ Δ} (h : Parallel r s) :
    Parallel (Subst.lift (τ := τ) r) (Subst.lift s) := by
  refine ⟨Map.lift h.1,?_⟩
  intro σ v
  cases v with
  | zero =>
    change Along _ _ (run (.var .zero) seed)
    rw [run_var]
    exact seed_related rfl
  | succ v =>
    change Along _ _ (run (s v).wk seed)
    rw [run_raise]
    exact Eq.mp (congrArg (fun z : Family σ (τ::Γ) =>
      Along (Subst.lift r) z (move (run (s v) seed) (shift (σ := τ)))) (shift_seed v))
      (Along.move (h.2 v) Map.shift Map.shift (Square.lift r))

end Idempotent_Ultrafilters.Higher.Lambda.Strict
