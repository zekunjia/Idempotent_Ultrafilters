module

public import Idempotent_Ultrafilters.ArithmeticMinimalRules

/-!
# Numerical derivations for subtraction and offsets

Only the two defining equations for each numerical recursion, numerical
congruence and quantifier-free induction enter these calculations.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Minimal

open Henkin Term Search CoreSearch

variable {Γ : Ctx}

def lower (x : Term Γ N) := recursor zero (.lam (.lam (.var (.succ .zero)))) x

def decrement : Term Γ (N ⇒ₜ R) := .lam (.lam (lower (.var .zero)))

def sub (x i : Term Γ N) := recursor x decrement i

namespace Resources

variable {L : Logic} (k : Resources L) {H : List (Form Γ)} {x y : Term Γ N}

include k

theorem succ_eq (e : L.derives H (.eq x y)) :
    L.derives H (.eq x.succ y.succ) := k.congr e (.succ (.var .zero))

theorem add_eq_left (e : L.derives H (.eq x y)) (i : Term Γ N) :
    L.derives H (.eq (add x i) (add y i)) := by
  have r : L.derives H (.eq (add x (i.wk.inst x)) (add y (i.wk.inst y))) :=
    k.congr e (add (.var .zero) i.wk)
  rwa [drop_wk,drop_wk] at r

theorem add_eq_right (i : Term Γ N) (e : L.derives H (.eq x y)) :
    L.derives H (.eq (add i x) (add i y)) := by
  have r : L.derives H (.eq (add (i.wk.inst x) x) (add (i.wk.inst y) y)) :=
    k.congr e (add i.wk (.var .zero))
  rwa [drop_wk,drop_wk] at r

theorem add_step (i j : Term Γ N) :
    L.derives H (.eq (add i j.succ) (add i j).succ) :=
  k.trans (k.equation (.recStep i inc j))
    (k.trans (k.atNum (.beta (.lam (.succ (.var .zero))) j) _)
      (k.equation (.beta (.succ (.var .zero)) _)))

theorem lower_step (i : Term Γ N) :
    L.derives H (.eq (lower i.succ) i) := by
  have e : L.derives H (.eq (lower i.succ) (i.wk.inst (lower i))) :=
    k.trans (k.equation (.recStep zero (.lam (.lam (.var (.succ .zero)))) i))
      (k.trans (k.atNum (.beta (.lam (.var (.succ .zero))) i) _)
        (k.equation (.beta i.wk _)))
  rwa [drop_wk] at e

theorem sub_step (i j : Term Γ N) :
    L.derives H (.eq (sub i j.succ) (lower (sub i j))) :=
  k.trans (k.equation (.recStep i decrement j))
    (k.trans (k.atNum (.beta (.lam (lower (.var .zero))) j) _)
      (k.equation (.beta (lower (.var .zero)) _)))

theorem zero_add (i : Term Γ N) :
    L.derives H (.eq (add zero i) i) := by
  let a : Term (N::Γ) N := .var .zero
  let p := Form.eq (add zero a) a
  have h : L.derives H (.all N p) :=
    k.induct p (.eq ..) (k.equation (.recZero zero inc))
      (k.trans (k.add_step zero a) (k.succ_eq L.first))
  exact L.spec k.num i h

theorem succ_add (i j : Term Γ N) :
    L.derives H (.eq (add i.succ j) (add i j).succ) := by
  let t : Term (N::N::Γ) N := .var (.succ .zero)
  let a : Term (N::N::Γ) N := .var .zero
  let p := Form.eq (add t.succ a) (add t a).succ
  have h : L.derives H (.all N (.all N p)) := by
    apply L.gen k.num
    apply k.induct p (.eq ..)
    · exact k.trans (k.equation (.recZero (.succ (.var .zero)) inc))
        (k.sym (k.succ_eq (k.equation (.recZero _ inc))))
    exact k.trans (k.add_step t.succ a) (k.succ_eq
      (k.trans L.first (k.sym (k.add_step t a))))
  have g : L.derives H (.eq (add (i.wk.inst j).succ j) (add (i.wk.inst j) j).succ) :=
    L.spec k.num j (L.spec k.num i h)
  rwa [drop_wk] at g

theorem rebuild (e : L.derives H (isZero x).neg) :
    L.derives H (.eq (lower x).succ x) := by
  let a : Term (N::Γ) N := .var .zero
  let p := Form.imp (isZero a).neg (.eq (lower a).succ a)
  have h : L.derives H (.all N p) :=
    k.induct p (.imp (.imp (.eq ..) .bot) (.eq ..))
      (L.intro (L.explode (L.mp L.first (k.refl _))))
      (L.intro (k.succ_eq (k.lower_step a)))
  exact L.mp (L.spec k.num x h) e

theorem offset (i : Term Γ N) (e : L.derives H (isZero x).neg) :
    L.derives H (.eq (add i.succ (lower x)) (add i x)) :=
  k.trans (k.succ_add i _) (k.trans (k.sym (k.add_step i _))
    (k.add_eq_right i (k.rebuild e)))

theorem subtract_offset (x y : Term Γ N) (e : L.derives H (isZero (sub x y)).neg) :
    L.derives H (.eq (add y.succ (lower (sub x y))) x) := by
  let t : Term (N::N::Γ) N := .var (.succ .zero)
  let a : Term (N::N::Γ) N := .var .zero
  let p := Form.imp (isZero (sub t a)).neg (.eq (add a (sub t a)) t)
  have h : L.derives H (.all N (.all N p)) := by
    apply L.gen k.num
    apply k.induct p (.imp (.imp (.eq ..) .bot) (.eq ..))
    · exact L.intro (k.trans (k.zero_add _) (k.equation (.recZero _ decrement)))
    apply L.intro
    have z : L.derives ((isZero (sub t a.succ)).neg::p::up (up H N) N)
        (isZero (sub t a)).neg := by
      apply L.intro
      exact L.mp (L.add L.first) (k.trans (k.sub_step t a)
        (k.trans (k.congr L.first (lower (.var .zero))) (k.equation (.recZero ..))))
    exact k.trans (k.add_eq_right a.succ (k.sub_step t a)) (k.trans (k.offset a z)
      (L.mp (L.add L.first) z))
  have g : L.derives H (.imp (isZero (sub (x.wk.inst y) y)).neg
      (.eq (add y (sub (x.wk.inst y) y)) (x.wk.inst y))) :=
    L.spec k.num y (L.spec k.num x h)
  rw [drop_wk] at g
  exact k.trans (k.offset y e) (L.mp g e)

end Resources

end Idempotent_Ultrafilters.Higher.Lambda.Minimal
