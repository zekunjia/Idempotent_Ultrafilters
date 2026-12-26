module

public import Idempotent_Ultrafilters.LambdaSKSubst

/-! # Compilation of defining equations without indexed identities -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.SK

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

theorem single (x : Term Γ σ) :
    Correspond (Subst.single (code x)) (Subst.single x) := by
  intro τ v
  cases v with
  | zero => exact .refl (code_fit _)
  | succ v => exact .refl (.var _)

theorem beta (b : Term (σ::Γ) τ) (x : Term Γ σ) :
    Conv (code (b.lam.app x)) (code (b.inst x)) :=
  (enter (code_lam b) (code_fit x)).trans (Correspond.term (single x) b)

theorem eta (f : Term Γ (σ ⇒ₜ τ)) :
    Conv (code ((f.wk.app (.var .zero)).lam)) (code f) :=
  .ext (code_fit _) (code_fit _) ((code_lam _).trans
    (.app (code_wk f).symm (.refl (.var _))))

theorem k_rule (x : Term Γ σ) (y : Term Γ τ) :
    Conv (code (((Term.K σ τ).app x).app y)) (code x) := by
  let t : Term (σ::Γ) (τ ⇒ₜ σ) := .lam (.var (.succ .zero))
  have e := (Conv.app (beta t x) (.refl (code_fit y))).trans (beta x.wk y)
  rwa [Term.drop_wk] at e

theorem s_rule (f : Term Γ (σ ⇒ₜ τ ⇒ₜ υ)) (g : Term Γ (σ ⇒ₜ τ)) (x : Term Γ σ) :
    Conv (code ((((Term.S σ τ υ).app f).app g).app x))
      (code ((f.app x).app (g.app x))) := by
  let t : Term ((σ ⇒ₜ τ ⇒ₜ υ)::Γ) ((σ ⇒ₜ τ) ⇒ₜ σ ⇒ₜ υ) :=
    .lam (.lam (.app (.app (.var (.succ (.succ .zero))) (.var .zero))
      (.app (.var (.succ .zero)) (.var .zero))))
  let b : Term ((σ ⇒ₜ τ)::Γ) (σ ⇒ₜ υ) :=
    .lam (.app (.app f.wk.wk (.var .zero)) (.app (.var (.succ .zero)) (.var .zero)))
  let c : Term (σ::Γ) υ := .app (.app f.wk (.var .zero)) (.app g.wk (.var .zero))
  have d : b.inst g = c.lam := by
    change Term.lam (.app (.app (f.wk.wk.subst (Subst.lift (Subst.single g))) (.var .zero))
      (.app g.wk (.var .zero))) = _
    rw [Term.drop_middle]
  have h := beta b g
  rw [d] at h
  have z := beta c x
  simp only [c,Term.app_inst,Term.drop_wk] at z
  exact (Conv.app ((Conv.app (beta t f) (.refl (code_fit g))).trans h)
    (.refl (code_fit x))).trans z

theorem defining {x y : Term Γ σ} (p : Equation Γ x y .recursion) :
    Conv (code x) (code y) := by
  cases p with
  | recZero a b => exact .recZero (code_fit a) (code_fit b)
  | recStep a b n => exact .recStep (code_fit a) (code_fit b) (code_fit n)
  | beta b x => exact beta b x
  | eta f => exact eta f
  | K => exact k_rule _ _
  | S f g x => exact s_rule f g x

end Idempotent_Ultrafilters.Higher.Lambda.SK
