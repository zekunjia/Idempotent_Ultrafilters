module

public import Idempotent_Ultrafilters.SearchBudgetOffset

/-! # Testing for zeros using only decision and a strict tail -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Budget

open Expr

variable {Γ : Ctx} {H : List (Sentence Γ)} {u : Var Γ F} {v : Var Γ R}

private theorem hit {x : Expr Γ N} (e : Trace H (isZero x)) (y : Expr Γ N) :
    Trace H (isZero (gate x y)) := by
  have z : Trace H (.eq (gate x (y.wk.inst x)) (gate zero (y.wk.inst zero))) :=
    e.congr (gate (.var .zero) y.wk)
  rw [drop,drop] at z
  exact z.trans (.eqn (.gateZero _))

private theorem miss {x : Expr Γ N} (e : Trace H (isZero x).neg) (y : Expr Γ N) :
    Trace H (.eq (gate x y) y) := by
  let i : Expr (N::Γ) N := .var .zero
  let p := Sentence.imp (isZero i).neg (.eq (gate i y.wk) y.wk)
  have ind : Trace H (.all num p) := by
    apply Trace.induct p (.imp (.imp .eq .bot) .eq)
    · exact .intro (.absurd (.mp top (.refl _)))
    exact .intro (.eqn (.gateStep i (y.wk.subst Expr.advance)))
  have r : Trace H (.imp (isZero x).neg
      (.eq (gate x (y.wk.inst x)) (y.wk.inst x))) := ind.spec x
  rw [drop] at r
  exact r.mp e

private theorem hold_zero (f : Expr Γ R) (i : Expr Γ N) (a : Trace H (isZero ((scan f).app i))) :
    Trace H (isZero ((scan f).app i.succ)) := by
  apply Trace.classical
  have d : Trace ((isZero ((scan f).app i.succ)).neg::H) (isZero (f.app i)).neg :=
    .intro (.mp top.add (.trans (.eqn (.scanStep f i)) (hit top _)))
  exact .mp top (.trans (.eqn (.scanStep f i)) (.trans (miss d _) a.add))

private theorem tail (j : Var Γ N) (a : Trace H (isZero (app (.var v) (.var j)))) :
    Trace H (.all num (isZero ((scan (.var (.succ v))).app
      (add (.succ (.var (.succ j))) (.var .zero))))) := by
  let f : Expr (N::Γ) R := .var (.succ v)
  let b : Expr (N::Γ) N := .succ (.var (.succ j))
  let i : Expr (N::Γ) N := .var .zero
  let p := isZero ((scan f).app (add b i))
  apply Trace.induct p .eq
  · exact .trans (.arg (.eqn (.addZero (.succ (.var j)))) (scan (.var v)))
      (.trans (.eqn (.scanStep (.var v) (.var j))) (hit a _))
  exact .trans (.arg (.eqn (.addStep b i)) (scan f)) (hold_zero f (add b i) top)

private theorem unchanged (d : (hasZero v).neg ∈ H) :
    Trace H (.all num (.eq ((scan (.var (.succ v))).app (.var .zero)) one)) := by
  let i : Expr (N::Γ) N := .var .zero
  let f : Expr (N::Γ) R := .var (.succ v)
  let p : Sentence (N::Γ) := .eq ((scan f).app i) one
  apply Trace.induct p .eq
  · exact .eqn (.scanZero _)
  have r : Trace (extend H N) (hasZero (.succ v)).neg :=
    .hyp (List.mem_map.mpr ⟨_,d,rfl⟩)
  have s : Trace (p::extend H N) (isZero (f.app i)).neg :=
    .intro (.mp r.add.add (.witness i top))
  exact .trans (.eqn (.scanStep f i)) (.trans (miss s _) top)

private theorem barred (x : Expr Γ R) (i : Expr Γ N) (a : Trace H (isZero (x.app i)))
    (b : Trace H (isZero ((bar x).app i))) : Trace H .bot := by
  have z : Trace H (.eq (sub one (x.app i)) (sub one zero)) :=
    a.congr (sub one (.var .zero))
  have g : Trace H (.eq ((bar x).app i) one) :=
    .trans (.eqn (.barAt _ _)) (z.trans (.eqn (.subZero _)))
  exact .mp .nz (g.sym.trans b)

theorem detected_to_zero (r : Trace H (inputs u)) (v : Var Γ R) :
    Trace H (.imp (detected u v) (hasZero v)) := by
  apply Trace.intro
  apply Trace.classical
  let J := (hasZero v).neg::detected u v::H
  have h : Trace J (above (scan (.var v)) zero) :=
    .spec zero (.mp (.spec (scan (.var v)) r.right.add.add) top.add)
  apply Trace.obtain h
  have e : (hasZero (.succ v)).neg ∈ extend J N :=
    List.mem_map.mpr ⟨_,List.mem_cons_self ..,rfl⟩
  exact .mp .nz (.trans ((unchanged e).spec (.var .zero)).sym.add top.right)

theorem zero_to_detected (r : inputs u ∈ H) (v : Var Γ R) :
    Trace H (.imp (hasZero v) (detected u v)) := by
  apply Trace.intro
  apply Trace.obtain top
  apply Trace.classical
  let A := isZero (app (.var (.succ (τ := N) v)) (.var .zero))
  let J := (detected (.succ u) (.succ v)).neg::A::extend (hasZero v::H) N
  let f : Expr (N::Γ) R := .var (.succ v)
  have w : Trace J (inputs (.succ u)) :=
    .add (.add (.hyp (List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ r,rfl⟩)))
  have h : Trace J (above (bar (scan f)) (.var .zero)) :=
    .spec (.var .zero) (.mp (.spec (bar (scan f)) w.right)
      (.mp (.spec (scan f) w.left) top))
  apply Trace.obtain h
  let j : Expr (N::N::Γ) N := .var (.succ .zero)
  let i : Expr (N::N::Γ) N := .var .zero
  let q := Sentence.and (isZero (sub i j)).neg (isZero ((bar (scan f.wk)).app i))
  have g : Trace (extend J N) (isZero (f.wk.app j)) :=
    .hyp (List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),rfl⟩)
  have e : Trace (q::extend J N) (.eq (add j.succ (lower (sub i j))) i) :=
    Trace.subtract_offset i j top.left
  have b : Trace (q::extend J N) (isZero ((scan f.wk).app (add j.succ (lower (sub i j))))) :=
    ((tail (.succ .zero) g).spec (lower (sub i j))).add
  exact barred (scan f.wk) i ((e.sym.arg _).trans b) top.right

end Idempotent_Ultrafilters.Higher.Lambda.Budget
