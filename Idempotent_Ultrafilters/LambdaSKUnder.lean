module

public import Idempotent_Ultrafilters.LambdaSKSyntax

/-! # Combinatory equations under a fresh input -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.SK

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

theorem Map.conv {r : Subst Γ Δ} (h : Map r) {x y : Term Γ σ} (e : Conv x y) :
    Conv (x.subst r) (y.subst r) := e.subst fun v => .refl (h v)

theorem under {f : Term Γ (σ ⇒ₜ τ)} {g : Term Δ (σ ⇒ₜ τ)} {r : Subst Γ Δ}
    {b : Term (σ::Γ) τ} {c : Term (σ::Δ) τ}
    (i : Fit f) (j : Fit g) (a : Map r)
    (u : Conv (f.wk.app (.var .zero)) b) (v : Conv (g.wk.app (.var .zero)) c)
    (e : Conv (b.subst (Subst.lift r)) c) : Conv (f.subst r) g := by
  have h := Map.conv (Map.lift (τ := σ) a) u
  rw [Term.subst,Term.wk_subst] at h
  exact .ext (i.subst a) j (h.trans (e.trans v.symm))

theorem enter {f : Term Γ (σ ⇒ₜ τ)} {b : Term (σ::Γ) τ}
    (a : Conv (f.wk.app (.var .zero)) b) {x : Term Γ σ} (h : Fit x) :
    Conv (f.app x) (b.inst x) := by
  have d := Map.conv (Map.single h) a
  change Conv ((f.wk.inst x).app x) (b.inst x) at d
  rwa [Term.drop_wk] at d

end Idempotent_Ultrafilters.Higher.Lambda.SK
