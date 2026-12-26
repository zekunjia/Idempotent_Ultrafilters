module

public import Idempotent_Ultrafilters.LambdaNumber

/-! # A zero-sensitive signal using only numerical recursion -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Search

open Term

variable {Γ : Ctx} {H : List (Form Γ)} {rules : ArithmeticRules}

def hold (b : Term Γ N) : Term Γ (N ⇒ₜ R) :=
  (K R N).app ((K N N).app b)

/-- Return zero at the first input zero, and otherwise return the second input. -/
def signal : Term Γ (N ⇒ₜ R) :=
  .lam (.lam (.recursor .zero (hold (.var .zero)) (.var (.succ .zero))))

private theorem signal_beta (a b : Term Γ N) :
    Proof false H (.eq ((signal.app a).app b) (recursor zero (hold b) a)) rules := by
  let body : Term (N::Γ) R :=
    .lam (.recursor .zero (hold (.var .zero)) (.var (.succ .zero)))
  let inner : Term (N::Γ) N := .recursor .zero (hold (.var .zero)) a.wk
  have h₁ : Proof false H (Equal R (signal.app a) inner.lam) rules :=
    .defining (.beta body a)
  have h₂ : Proof false H (.eq (inner.lam.app b) (recursor zero (hold b) (a.wk.inst b))) rules :=
    .defining (.beta inner b)
  rw [drop_wk] at h₂
  exact (h₁.fn b).trans h₂

theorem signal_zero (b : Term Γ N) :
    Proof false H (.eq ((signal.app zero).app b) zero) rules :=
  (signal_beta zero b).trans (.defining (.recZero _ _))

theorem hold_step (a b i : Term Γ N) :
    Proof false H (.eq (recursor a (hold b) i.succ) b) rules := by
  have h : Proof false H (Equal R ((hold b).app i) ((K N N).app b)) rules :=
    .defining (.K _ _)
  exact Proof.trans (.defining (.recStep _ _ _))
    ((h.fn _).trans (.defining (.K b (recursor a (hold b) i))))

theorem signal_succ (a b : Term Γ N) :
    Proof false H (.eq ((signal.app a.succ).app b) b) rules :=
  (signal_beta a.succ b).trans (hold_step zero b a)

theorem signal_first {a : Term Γ N} (ha : Proof false H (isZero a) rules) (b : Term Γ N) :
    Proof false H (isZero ((signal.app a).app b)) rules := by
  have h : Proof false H (Equal R (signal.app a) (signal.app zero)) rules :=
    Proof.extArg (a := a) (b := zero) ha signal
  exact (h.fn b).trans (signal_zero b)

theorem signal_nonzero {a : Term Γ N} (ha : Proof false H (isZero a).neg rules)
    (b : Term Γ N) : Proof false H (.eq ((signal.app a).app b) b) rules := by
  let x : Term (N::Γ) N := .var .zero
  let p : Form (N::Γ) := .imp (isZero x).neg (.eq ((signal.app x).app b.wk) b.wk)
  have h : Proof false H (.all N p) rules := by
    apply Proof.induction p (.inr (.imp (.imp (.eq _ _) .bot) (.eq _ _)))
    · exact .intro (explode (.mp first (.eqRefl zero)))
    · exact .intro (signal_succ x (b.wk.subst advance))
  have g : Proof false H
      (.imp (isZero a).neg (.eq ((signal.app a).app (b.wk.inst a)) (b.wk.inst a))) rules :=
    h.spec a
  rw [drop_wk] at g
  exact .mp g ha

theorem signal_later (a : Term Γ N) {b : Term Γ N} (hb : Proof false H (isZero b) rules) :
    Proof false H (isZero ((signal.app a).app b)) rules := by
  apply Lambda.split (isZero a)
  · exact signal_first first b
  · exact (signal_nonzero first b).trans hb.add

end Idempotent_Ultrafilters.Higher.Lambda.Search
