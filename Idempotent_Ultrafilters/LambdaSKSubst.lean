module

public import Idempotent_Ultrafilters.LambdaSKBuild

/-! # Naturality of bracket abstraction up to combinatory conversion -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.SK

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

/-- Substitutions may occur under any finite series of binders. -/
private theorem natural (P : ∀ {A B}, Subst A B → Subst A B → Prop)
    (next : ∀ {A B} {a b : Subst A B} (σ : Ty), P a b → P (Subst.lift (τ := σ) a) (Subst.lift b))
    (x : Term Θ σ) {u v : Subst Θ Ξ} (e : P u v)
    (h : ∀ {A B : Ctx} {a b : Subst A B}, P a b →
      ∀ {τ : Ty} (w : Var A τ), Conv (a w) (code (b w))) :
    Conv ((code x).subst u) (code (x.subst v)) := by
  induction x generalizing Ξ with
  | var w => exact h e w
  | zero => exact .refl .zero
  | prim => exact .refl ((Fit.K N N).app .zero)
  | bin => exact .refl ((Fit.K R N).app ((Fit.K N N).app .zero))
  | app _ _ ih jh => exact .app (ih e) (jh e)
  | succ _ ih => exact .app (.refl .suc) (ih e)
  | recursor _ _ _ ih jh kh =>
    exact .app (.app (.app (.refl .recConst) (ih e)) (jh e)) (kh e)
  | lam b ih =>
    exact under (code_fit _) (code_fit _) (fun w => (h e w).left)
      (code_lam b) (code_lam _) (ih (next _ e))

private def Vars (r s : Subst Γ Δ) :=
  ∀ {τ} (v : Var Γ τ), ∃ w, r v = Term.var w ∧ s v = Term.var w

private theorem Vars.lift {r s : Subst Γ Δ} (σ : Ty) (h : Vars r s) :
    Vars (Subst.lift (τ := σ) r) (Subst.lift s) := by
  intro τ v
  cases v with
  | zero => exact ⟨_,rfl,rfl⟩
  | succ v =>
    obtain ⟨w,l,m⟩ := h v
    exact ⟨.succ w,congrArg Term.wk l,congrArg Term.wk m⟩

theorem code_wk (x : Term Γ σ) : Conv (code x).wk (code (x.wk (τ := τ))) := by
  rw [Term.wk_eq_subst,Term.wk_eq_subst]
  apply natural Vars Vars.lift x (fun _ => ⟨_,rfl,rfl⟩)
  intro A B a b e t v
  obtain ⟨w,l,m⟩ := e v
  change a v = Term.var w at l
  change b v = Term.var w at m
  rw [l,m]
  exact .refl (.var _)

variable {r s : Subst Γ Δ}

def Correspond (r s : Subst Γ Δ) := ∀ {τ} (v : Var Γ τ), Conv (r v) (code (s v))

theorem Correspond.lift (h : Correspond r s) :
    Correspond (Subst.lift (τ := τ) r) (Subst.lift s) := by
  intro σ v
  cases v with
  | zero => exact .refl (.var _)
  | succ v => exact (h v).wk.trans (code_wk _)

theorem Correspond.term (h : Correspond r s) (x : Term Γ σ) :
    Conv ((code x).subst r) (code (x.subst s)) := by
  exact natural Correspond (fun _ z => Correspond.lift z) x h (fun z => z)

end Idempotent_Ultrafilters.Higher.Lambda.SK
