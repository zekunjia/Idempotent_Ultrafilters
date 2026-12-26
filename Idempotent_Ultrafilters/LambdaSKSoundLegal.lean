module

public import Idempotent_Ultrafilters.LambdaSKLogic

/-! # Admissible formulas throughout combinatory derivations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.SK

variable {Γ : Ctx} {σ : Ty} {H : List (Form Γ)} {p : Form Γ}

theorem Fit.equal {x y : Term Γ σ} (a : Fit x) (b : Fit y) : Legal (Equal σ x y) := by
  induction σ generalizing Γ with
  | N => exact .eq (.refl a) (.refl b)
  | arr _ _ _ ih => exact .all (ih (a.wk.app (.var _)) (b.wk.app (.var _)))

theorem Map.choose (t : Ty) : Map (Lambda.choose (Γ := Γ) t) := by
  intro τ v
  match v with
  | .zero => exact .app (.var _) (.var _)
  | .succ .zero | .succ (.succ _) => exact .var _

/-- The conclusion contains only variables, applications, and the five
combinatory constants, regardless of unused hypotheses. -/
theorem Derive.legal (d : Derive H p) : Legal p := by
  induction d with
  | hyp _ f => exact f
  | intro f _ ih => exact .imp f ih
  | mp _ _ ih _ => cases ih with | imp _ b => exact b
  | classical f _ _ => exact f
  | conj _ _ ih jh => exact .and ih jh
  | left _ ih => cases ih with | and a _ => exact a
  | right _ ih => cases ih with | and _ b => exact b
  | gen _ ih => exact .all ih
  | spec _ f _ ih => cases ih with | all a => exact a.inst f
  | witness _ _ a _ _ => exact .ex a
  | obtain a _ _ _ _ => exact a
  | refl _ a => exact a.equal a
  | replace _ a _ c _ _ _ _ => exact a.inst c
  | conv e => exact e.left.equal e.right
  | convert _ e _ => exact e.right
  | context _ _ ih => exact ih
  | nonzero _ f => exact .imp (.eq (.refl (.app .suc f)) (.refl .zero)) .bot
  | injective _ _ a b =>
    exact .imp (.eq (.refl (.app .suc a)) (.refl (.app .suc b))) (.eq (.refl a) (.refl b))
  | induction _ _ a _ _ _ _ => exact .all a
  | ac _ _ a => exact .imp (.all (.ex a)) (.ex (.all (a.subst (Map.choose R))))

end Idempotent_Ultrafilters.Higher.Lambda.SK
