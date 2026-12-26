module

public import Idempotent_Ultrafilters.ArithmeticMinimalFc

/-! # Detecting a zero in the numerical-observation fragment -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Minimal

open Ty Term Search SmallSearch

variable {Γ : Ctx} {H : List (Form Γ)} {u : Var Γ F} {v : Var Γ R}

private theorem step (f : Term Γ R) (i : Term Γ N) :
    Trace H (.eq ((scan f).atNum i.succ) (gate.two (f.atNum i) ((scan f).atNum i))) :=
  (Trace.eqn (.recStep one (update f) i)).trans
    ((Trace.atOne (.distribute (constant 0 gate) f i) _).trans
      (Trace.atTwo (.const gate i) _ _))

private theorem gate_cases (a b : Term Γ N) :
    Trace H (.imp (isZero a).neg (.eq (gate.two a b) b)) := by
  let i : Term (N::Γ) N := .var .here
  let p : Form (N::Γ) := .imp (isZero i).neg (.eq (gate.two i b.wk) b.wk)
  have w : Trace H (.all N p) :=
    .induct p (.imp (.imp (.eq ..) .bot) (.eq ..))
      (.intro (Trace.absurd (.mp top (.refl zero)))) (.intro (.eqn (.gateStep ..)))
  have r : Trace H (.imp (isZero a).neg
      (.eq (gate.two a (b.wk.subst (plug a))) (b.wk.subst (plug a)))) := .spec a w
  rwa [drop_wk] at r

private theorem gate_first {a : Term Γ N} (e : Trace H (isZero a)) (b : Term Γ N) :
    Trace H (isZero (gate.two a b)) := by
  have t : Trace H (.eq (gate.two a (b.wk.subst (plug a)))
      (gate.two zero (b.wk.subst (plug zero)))) := e.congr (gate.two (.var .here) b.wk)
  rw [drop_wk,drop_wk] at t
  exact t.trans (.eqn (.gateZero _))

private theorem gate_last (a : Term Γ N) {b : Term Γ N} (e : Trace H (isZero b)) :
    Trace H (isZero (gate.two a b)) := by
  apply Trace.classical
  have n : Trace ((isZero (gate.two a b)).neg::H) (isZero a).neg :=
    .intro (.mp top.add (gate_first top b))
  exact .mp top ((Trace.mp (gate_cases a b) n).trans e.add)

private theorem tails (j : Var Γ N) (e : Trace H (isZero (atNum (.var v) (.var j)))) :
    Trace H (.all N (isZero ((scan (.var (.there v))).atNum
      (plus (succ (.var (.there j))) (.var .here))))) := by
  let f : Term (N::Γ) R := .var (.there v)
  let b : Term (N::Γ) N := succ (.var (.there j))
  let i : Term (N::Γ) N := .var .here
  let p := isZero ((scan f).atNum (plus b i))
  apply Trace.induct p (.eq ..)
  · exact ((Trace.eqn (.recZero (succ (.var j)) increment)).input (scan (.var v))).trans
      ((step (.var v) (.var j)).trans (gate_first e _))
  have a : Trace (p::up H N) (.eq (plus b i.succ) (plus b i).succ) :=
    (Trace.eqn (.recStep b increment i)).trans (.atOne (.const _ _) _)
  exact (a.input (scan f)).trans ((step f (plus b i)).trans (gate_last _ top))

private theorem unchanged (v : Var Γ R) (e : (hasZero v).neg ∈ H) : Trace H (forever v) := by
  let f : Term (N::Γ) R := .var (.there v)
  let i : Term (N::Γ) N := .var .here
  let p : Form (N::Γ) := .eq ((scan f).atNum i) one
  apply Trace.induct p (.eq ..)
  · exact .eqn (.recZero ..)
  have m : Trace (up H N) (hasZero (.there v)).neg := .hyp (List.mem_map.mpr ⟨_,e,rfl⟩)
  have a : Trace (p::up H N) (isZero (f.atNum i)).neg :=
    .intro (.mp m.add.add (.witness i top))
  exact (step f i).trans ((Trace.mp (gate_cases _ _) a).trans top)

private theorem opposite_clash (x : Term Γ R) (i : Term Γ N)
    (d : Trace H (isZero (x.atNum i))) (e : Trace H (isZero ((bar x).atNum i))) :
    Trace H .bot := by
  have a : Trace H (.eq ((bar x).atNum i) one) :=
    (Trace.eqn (.distribute (constant 0 complementBit) x i)).trans
      ((Trace.atOne (.const complementBit i) _).trans
        ((d.input complementBit).trans (.eqn .bitZero)))
  exact .mp one_nz (a.sym.trans e)

private theorem unbounded (r : Trace H (requirements u)) (x : Term Γ R)
    (d : Trace H (mem (.var u) x)) (j : Term Γ N) : Trace H (later x j) := by
  have a : Trace H (.ex N (isZero ((x.wk.wk.subst (lift (plug j))).atNum
      (plus j.wk.succ (.var .here))))) := .spec j (.mp (.spec x r.right) d)
  rwa [drop_middle] at a

theorem detected_to_zero (r : Trace H (requirements u)) (v : Var Γ R) :
    Trace H (.imp (detected u v) (hasZero v)) := by
  apply Trace.intro
  apply Trace.classical
  apply Trace.obtain (unbounded (H := (hasZero v).neg::detected u v::H)
    r.add.add (scan (.var v)) top.add zero)
  have g : Trace (up ((hasZero v).neg::detected u v::H) N) (forever (.there v)) :=
    unchanged _ (List.mem_map.mpr ⟨_,List.mem_cons_self ..,rfl⟩)
  exact .mp one_nz ((g.spec (plus zero.succ (.var .here))).sym.add.trans top)

theorem zero_to_detected (r : requirements u ∈ H) (v : Var Γ R) :
    Trace H (.imp (hasZero v) (detected u v)) := by
  apply Trace.intro
  apply Trace.obtain top
  let H' := isZero (atNum (.var (.there (s := N) v)) (.var .here)) :: up (hasZero v::H) N
  let f := scan (.var (.there (s := N) v))
  have r' : Trace H' (requirements (.there u)) :=
    Trace.add (.hyp (List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ r,rfl⟩))
  apply Trace.classical
  let H'' := (detected (.there u) (.there v)).neg::H'
  have d : Trace H'' (mem (.var (.there u)) (bar f)) :=
    .mp (.spec f r'.add.left) top
  apply Trace.obtain (unbounded r'.add _ d (.var .here))
  have g : Trace (up H'' N) (isZero
      (atNum (.var (.there (.there v))) (.var (.there .here)))) :=
    .hyp (List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),rfl⟩)
  exact opposite_clash (scan (.var (.there (.there v))))
    (plus (succ (.var (.there .here))) (.var .here))
    ((tails (.there .here) g).spec (.var .here)).add top

end Idempotent_Ultrafilters.Higher.Fc.Minimal
