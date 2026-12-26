module

public import Idempotent_Ultrafilters.LambdaStrictInstances

/-! # Observing a reduced abstraction at the newest variable -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ : Ctx} {σ : Ty}

private theorem eval_newest (f : Term Γ (σ ⇒ₜ N)) :
    eval (f.wk.app (.var .zero)) seed =
      run f seed shift (seed (.zero (σ := σ))) := by
  change run f.wk seed Term.var (run (.var .zero) seed) = _
  rw [run_raise,run_var]
  unfold move
  rw [seq_right]

theorem reduce_pointwise (s : Arg σ) (f : Term Γ (σ ⇒ₜ N)) :
    reduce f = (reduce (f.wk.app (.var .zero))).lam := by
  change reduce f = Term.lam (eval (f.wk.app (.var .zero)) seed)
  rw [eval_newest]
  rcases s with rfl|rfl <;> rfl

private theorem at_newest (s : Arg σ) {b : Term (σ::Γ) N} (h : Fit b) :
    Conv (b.lam.wk.app (.var .zero)) b := by
  let ρ : Subst (σ::Γ) (σ::σ::Γ) := Subst.lift shift
  have hb : (b.subst ρ).inst (.var .zero) = b := by
    rw [Term.inst,Term.subst_subst]
    refine Eq.trans ?_ b.subst_id
    congr 1
    funext _ v
    cases v <;> rfl
  rw [Term.wk_eq_subst]
  have beta := Conv.beta s (b := b.subst ρ) (h.subst (Map.lift Map.shift))
    (x := .var .zero) (.var s.small _)
  rw [hb] at beta
  exact beta

theorem reduce_app_newest (s : Arg σ) (f : Term Γ (σ ⇒ₜ N)) :
    Conv (reduce (f.wk.app (.var .zero))) ((reduce f).wk.app (.var .zero)) := by
  rw [reduce_pointwise s f]
  exact (at_newest s (reduce_fit (.inl rfl))).symm

end Idempotent_Ultrafilters.Higher.Lambda.Strict
