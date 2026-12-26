module

public import Idempotent_Ultrafilters.ArithmeticBudgetFcStock

/-! # Truncated differences and successor offsets in the combinator language -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Minimal

open Term Search SmallSearch

variable {Γ : Ctx} {H : List (Form Γ)} {x y : Term Γ N}

private theorem succ_eq (e : Trace H (.eq x y)) : Trace H (.eq x.succ y.succ) :=
  e.input (.prim 0 Nat.succ Primrec.succ)

private theorem plus_eq (i : Term Γ N) (e : Trace H (.eq x y)) :
    Trace H (.eq (plus i x) (plus i y)) := by
  have r : Trace H (.eq (plus (i.wk.subst (plug x)) x) (plus (i.wk.subst (plug y)) y)) :=
    e.congr (plus i.wk (.var .here))
  rwa [drop_wk,drop_wk] at r

private theorem plus_step (i j : Term Γ N) : Trace H (.eq (plus i j.succ) (plus i j).succ) :=
  (Trace.eqn (.recStep i increment j)).trans (.atOne (.const _ _) _)

private theorem zero_plus (i : Term Γ N) : Trace H (.eq (plus zero i) i) := by
  let a : Term (N::Γ) N := .var .here
  let p := Form.eq (plus zero a) a
  have h : Trace H (.all N p) :=
    .induct p (.eq ..) (.eqn (.recZero zero increment))
      ((plus_step zero a).trans (succ_eq top))
  exact .spec i h

private theorem succ_plus (i j : Term Γ N) :
    Trace H (.eq (plus i.succ j) (plus i j).succ) := by
  let t : Term (N::N::Γ) N := .var (.there .here)
  let a : Term (N::N::Γ) N := .var .here
  let p := Form.eq (plus t.succ a) (plus t a).succ
  have h : Trace H (.all N (.all N p)) := by
    apply Trace.gen
    apply Trace.induct p (.eq ..)
    · exact .trans (.eqn (.recZero (succ (.var .here)) increment))
        (succ_eq (Trace.eqn (.recZero _ increment))).sym
    exact (plus_step t.succ a).trans (succ_eq (top.trans (plus_step t a).sym))
  have g : Trace H (.eq (plus (i.wk.subst (plug j)).succ j)
      (plus (i.wk.subst (plug j)) j).succ) := .spec j (.spec i h)
  rwa [drop_wk] at g

namespace Available

variable (s : Available H)
include s

theorem rebuild (e : Trace H (isZero x).neg) : Trace H (.eq (lower x).succ x) := by
  let a : Term (N::Γ) N := .var .here
  let p := Form.imp (isZero a).neg (.eq (lower a).succ a)
  have h : Trace H (.all N p) :=
    .induct p (.imp (.imp (.eq ..) .bot) (.eq ..))
      (.intro (Trace.absurd (.mp top (.refl zero))))
      (.intro (succ_eq (((s.wk N).lower_step a).add.add)))
  exact .mp (.spec x h) e

theorem offset (i : Term Γ N) (e : Trace H (isZero x).neg) :
    Trace H (.eq (plus i.succ (lower x)) (plus i x)) :=
  (succ_plus i _).trans ((plus_step i _).sym.trans (plus_eq i (s.rebuild e)))

theorem subtract_offset (x y : Term Γ N) (e : Trace H (isZero (minus x y)).neg) :
    Trace H (.eq (plus y.succ (lower (minus x y))) x) := by
  let t : Term (N::N::Γ) N := .var (.there .here)
  let a : Term (N::N::Γ) N := .var .here
  let p := Form.imp (isZero (minus t a)).neg (.eq (plus a (minus t a)) t)
  have h : Trace H (.all N (.all N p)) := by
    apply Trace.gen
    apply Trace.induct p (.imp (.imp (.eq ..) .bot) (.eq ..))
    · exact .intro ((zero_plus _).trans ((s.wk N).minus_zero _).add)
    apply Trace.intro
    have w : Available ((isZero (minus t a.succ)).neg::p::up (up H N) N) :=
      ((s.wk N).wk N).add.add
    have z : Trace ((isZero (minus t a.succ)).neg::p::up (up H N) N)
        (isZero (minus t a)).neg := by
      apply Trace.intro
      exact .mp top.add ((w.minus_step t a).add.trans
        ((top.congr (lower (.var .here))).trans w.lower_zero.add))
    exact (plus_eq a.succ (w.minus_step t a)).trans
      ((w.offset a z).trans (.mp top.add z))
  have g : Trace H (.imp (isZero (minus (x.wk.subst (plug y)) y)).neg
      (.eq (plus y (minus (x.wk.subst (plug y)) y)) (x.wk.subst (plug y)))) :=
    .spec y (.spec x h)
  rw [drop_wk] at g
  exact (s.offset y e).trans (.mp g e)

end Available

end Idempotent_Ultrafilters.Higher.Fc.Minimal
