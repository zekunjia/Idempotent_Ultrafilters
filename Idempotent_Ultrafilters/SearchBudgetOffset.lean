module

public import Idempotent_Ultrafilters.SearchBudgetTrace

/-! # Numerical induction from a strict-tail witness to an offset -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Budget.Trace

open Expr

variable {Γ : Ctx} {H : List (Sentence Γ)} {x y : Expr Γ N}

theorem succ_eq (e : Trace H (.eq x y)) :
    Trace H (.eq x.succ y.succ) := Trace.congr e (.succ (.var .zero))

theorem add_eq_right (i : Expr Γ N) (e : Trace H (.eq x y)) :
    Trace H (.eq (Expr.add i x) (Expr.add i y)) := by
  have r : Trace H (.eq (Expr.add (i.wk.inst x) x) (Expr.add (i.wk.inst y) y)) :=
    Trace.congr e (Expr.add i.wk (.var .zero))
  rwa [drop,drop] at r

theorem zero_add (i : Expr Γ N) :
    Trace H (.eq (Expr.add zero i) i) := by
  let a : Expr (N::Γ) N := .var .zero
  let p := Sentence.eq (Expr.add zero a) a
  have h : Trace H (.all num p) :=
    Trace.induct p .eq (Trace.eqn (.addZero zero))
      (Trace.trans (Trace.eqn (.addStep zero a)) (Trace.succ_eq top))
  exact Trace.spec i h

theorem succ_add (i j : Expr Γ N) :
    Trace H (.eq (Expr.add i.succ j) (Expr.add i j).succ) := by
  let t : Expr (N::N::Γ) N := .var (.succ .zero)
  let a : Expr (N::N::Γ) N := .var .zero
  let p := Sentence.eq (Expr.add t.succ a) (Expr.add t a).succ
  have h : Trace H (.all num (.all num p)) := by
    apply Trace.gen
    apply Trace.induct p .eq
    · exact Trace.trans (Trace.eqn (.addZero (.succ (.var .zero))))
        (Trace.sym (Trace.succ_eq (Trace.eqn (.addZero _))))
    exact Trace.trans (Trace.eqn (.addStep t.succ a)) (Trace.succ_eq
      (Trace.trans top (Trace.sym (Trace.eqn (.addStep t a)))))
  have g : Trace H (.eq (Expr.add (i.wk.inst j).succ j) (Expr.add (i.wk.inst j) j).succ) :=
    Trace.spec j (Trace.spec i h)
  rwa [drop] at g

theorem rebuild (e : Trace H (isZero x).neg) :
    Trace H (.eq (lower x).succ x) := by
  let a : Expr (N::Γ) N := .var .zero
  let p := Sentence.imp (isZero a).neg (.eq (lower a).succ a)
  have h : Trace H (.all num p) :=
    Trace.induct p (.imp (.imp .eq .bot) .eq)
      (Trace.intro (Trace.absurd (Trace.mp top (Trace.refl _))))
      (Trace.intro (Trace.succ_eq (Trace.eqn (.lowerStep a))))
  exact Trace.mp (Trace.spec x h) e

theorem offset (i : Expr Γ N) (e : Trace H (isZero x).neg) :
    Trace H (.eq (Expr.add i.succ (lower x)) (Expr.add i x)) :=
  Trace.trans (Trace.succ_add i _) (Trace.trans (Trace.sym (Trace.eqn (.addStep i _)))
    (Trace.add_eq_right i (Trace.rebuild e)))

theorem subtract_offset (x y : Expr Γ N) (e : Trace H (isZero (sub x y)).neg) :
    Trace H (.eq (Expr.add y.succ (lower (sub x y))) x) := by
  let t : Expr (N::N::Γ) N := .var (.succ .zero)
  let a : Expr (N::N::Γ) N := .var .zero
  let p := Sentence.imp (isZero (sub t a)).neg (.eq (Expr.add a (sub t a)) t)
  have h : Trace H (.all num (.all num p)) := by
    apply Trace.gen
    apply Trace.induct p (.imp (.imp .eq .bot) .eq)
    · exact Trace.intro (Trace.trans (Trace.zero_add _) (Trace.eqn (.subZero _)))
    apply Trace.intro
    have z : Trace ((isZero (sub t a.succ)).neg::p::extend (extend H N) N)
        (isZero (sub t a)).neg := by
      apply Trace.intro
      exact Trace.mp (Trace.add top) (Trace.trans (Trace.eqn (.subStep t a))
        (Trace.trans (Trace.congr top (lower (.var .zero))) (Trace.eqn .lowerZero)))
    exact Trace.trans (Trace.add_eq_right a.succ (Trace.eqn (.subStep t a)))
      (Trace.trans (Trace.offset a z) (Trace.mp (Trace.add top) z))
  have g : Trace H (.imp (isZero (sub (x.wk.inst y) y)).neg
      (.eq (Expr.add y (sub (x.wk.inst y) y)) (x.wk.inst y))) :=
    Trace.spec y (Trace.spec x h)
  rw [drop] at g
  exact Trace.trans (Trace.offset y e) (Trace.mp g e)

end Idempotent_Ultrafilters.Higher.Lambda.Budget.Trace
