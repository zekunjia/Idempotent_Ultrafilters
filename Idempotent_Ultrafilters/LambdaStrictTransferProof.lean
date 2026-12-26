module

public import Idempotent_Ultrafilters.LambdaStrictTransfer

/-! # Transfer from the restricted rule system to strict deductions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict.Translation

variable {Γ : Ctx} {H : List (Form Γ)} {p : Form Γ} {σ : Ty}
variable (T : Translation)

private theorem up_context (H : List (Form Γ)) (s : Small σ) :
    List.Forall₂ EqForm ((up H σ).map T.form) (up (H.map T.form) σ) := by
  induction H with
  | nil => exact .nil
  | cons p _ ih => exact .cons (T.wk s p) ih

theorem transfer (d : Low.Derive .recursion H p) : Derive (H.map T.form) (T.form p) := by
  induction d with
  | hyp h => exact .hyp (List.mem_map.mpr ⟨_,h,rfl⟩) (T.legal _)
  | intro _ ih =>
    rw [T.imp]
    exact .intro (T.legal _) ih
  | mp _ _ ih jh =>
    rw [T.imp] at ih
    exact .mp ih jh
  | classical _ ih =>
    rw [List.map_cons,Form.neg,T.imp,T.bot] at ih
    exact .classical (T.legal _) ih
  | conj _ _ ih jh =>
    rw [T.and]
    exact .conj ih jh
  | left _ ih =>
    rw [T.and] at ih
    exact .left ih
  | right _ ih =>
    rw [T.and] at ih
    exact .right ih
  | gen s _ ih =>
    rw [T.all s]
    exact .gen s (ih.context (T.up_context _ s))
  | spec s x _ ih =>
    rw [T.all s] at ih
    exact .convert (.spec s (T.term x) (T.fit s) ih) (T.inst s _ x).symm
  | witness s x _ ih =>
    rw [T.ex s]
    exact .witness s (T.term x) (T.fit s) (T.legal _) (ih.convert (T.inst s _ x))
  | obtain s _ _ ih jh =>
    rw [T.ex s] at ih
    exact .obtain s ih ((jh.context (.cons (T.legal _) (T.up_context _ s))).convert (T.wk s _))
  | refl x =>
    rw [T.eq]
    exact .refl _ (T.fit (.inl rfl))
  | replace s r _ _ ih jh =>
    exact .convert (.replace s (T.form r) (T.legal _) (T.fit s) (T.fit s)
      (ih.convert (T.equal s _ _)) (jh.convert (T.inst s r _))) (T.inst s r _).symm
  | defining q e =>
    rw [T.eq]
    exact .conv (T.defining q e)
  | nonzero x =>
    rw [Form.neg,T.imp,T.bot,T.eq,T.succ,T.zero]
    exact .nonzero _ (T.fit (.inl rfl))
  | injective x y =>
    rw [T.imp,T.eq,T.eq,T.succ,T.succ]
    exact .injective _ _ (T.fit (.inl rfl)) (T.fit (.inl rfl))
  | induction r q _ _ ih jh =>
    have s : Small N := .inl rfl
    rw [T.all s]
    have z := ih.convert (T.inst s r .zero)
    rw [T.zero] at z
    exact .induction (T.form r) (T.qf q) (T.legal r) z
      ((jh.context (.cons (T.legal _) (T.up_context _ s))).convert (T.advance r))
  | ac r h => exact .convert (.ac (T.form r) (T.qf h) (T.legal _)) (T.choice r).symm

end Idempotent_Ultrafilters.Higher.Lambda.Strict.Translation
