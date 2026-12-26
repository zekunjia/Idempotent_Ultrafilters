module

public import Idempotent_Ultrafilters.LambdaSKTransfer

/-! # Finite-type arithmetic in the unindexed combinatory calculus -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.SK.Translation

variable {Γ : Ctx} {H : List (Form Γ)} {p : Form Γ}
variable (T : Translation)

private theorem up_context (H : List (Form Γ)) (σ : Ty) :
    List.Forall₂ EqForm ((up H σ).map T.form) (up (H.map T.form) σ) := by
  induction H with
  | nil => exact .nil
  | cons p _ ih => exact .cons (T.wk p) ih

private theorem transfer_rec {rules : ArithmeticRules} (d : Proof false H p rules)
    (hr : rules = .recursion) : Derive (H.map T.form) (T.form p) := by
  induction d with
  | hyp h => exact .hyp (List.mem_map.mpr ⟨_,h,rfl⟩) (T.legal _)
  | intro _ ih =>
    rw [T.imp]
    exact .intro (T.legal _) (ih hr)
  | mp _ _ ih jh =>
    have a := ih hr
    rw [T.imp] at a
    exact .mp a (jh hr)
  | classical _ ih =>
    have a := ih hr
    rw [List.map_cons,Form.neg,T.imp,T.bot] at a
    exact .classical (T.legal _) a
  | conj _ _ ih jh =>
    rw [T.and]
    exact .conj (ih hr) (jh hr)
  | left _ ih =>
    have a := ih hr
    rw [T.and] at a
    exact .left a
  | right _ ih =>
    have a := ih hr
    rw [T.and] at a
    exact .right a
  | gen _ ih =>
    rw [T.all]
    exact .gen ((ih hr).context (T.up_context _ _))
  | spec x _ ih =>
    have a := ih hr
    rw [T.all] at a
    exact .convert (.spec (T.term x) (T.fit x) a) (T.inst _ x).symm
  | witness x _ ih =>
    rw [T.ex]
    exact .witness (T.term x) (T.fit x) (T.legal _) ((ih hr).convert (T.inst _ x))
  | obtain _ _ ih jh =>
    have a := ih hr
    rw [T.ex] at a
    exact .obtain (T.legal _) a
      (((jh hr).context (.cons (T.legal _) (T.up_context _ _))).convert (T.wk _))
  | refl x => exact .convert (.refl _ (T.fit x)) (T.equal x x).symm
  | replace r _ _ ih jh =>
    exact .convert (.replace (T.form r) (T.legal r) (T.fit _) (T.fit _)
      ((ih hr).convert (T.equal _ _)) ((jh hr).convert (T.inst r _))) (T.inst r _).symm
  | defining d =>
    cases hr
    exact .convert (.conv (T.defining d)) (T.equal _ _).symm
  | nonzero x =>
    rw [Form.neg,T.imp,T.bot,T.eq,T.succ,T.zero]
    exact .nonzero _ (T.fit x)
  | injective x y =>
    rw [T.imp,T.eq,T.eq,T.succ,T.succ]
    exact .injective _ _ (T.fit x) (T.fit y)
  | induction r h _ _ ih jh =>
    rw [T.all]
    have z := (ih hr).convert (T.inst r .zero)
    rw [T.zero] at z
    exact .induction (T.form r) (T.qf (h.resolve_left (by decide))) (T.legal r) z
      (((jh hr).context (.cons (T.legal r) (T.up_context _ _))).convert (T.advance r))
  | ac r _ b =>
    obtain ⟨rfl,h⟩ := b.resolve_left (by decide)
    exact .convert (.ac (T.form r) (T.qf h) (T.legal r)) (T.choice r).symm

theorem transfer (d : Bare H p) : Derive (H.map T.form) (T.form p) :=
  T.transfer_rec d rfl

end Idempotent_Ultrafilters.Higher.Lambda.SK.Translation
