module

public import Idempotent_Ultrafilters.FcElementaryDescent

/-!
# Correctness of a recursively specified equality tester

The four equations distinguish zero and successor and cancel a pair
of successors. The proof uses only quantifier-free induction.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.SmallSearch

open Ty Term Search

variable {Γ : Ctx} {H : List (Form Γ)} {x y : Term Γ N}

def equations : Form Γ :=
  let i : Term (N::Γ) N := .var .here
  let j : Term (N::N::Γ) N := .var .here
  .and (isZero (testEqual zero zero)) <|
  .and (.all N (.eq (testEqual i.succ zero) one)) <|
  .and (.all N (.eq (testEqual zero i.succ) one))
    (.all N (.all N (.eq (testEqual i.wk.succ j.succ) (testEqual i.wk j))))

theorem equations_valid (e : Env Γ) : (equations (Γ := Γ)).holds e :=
  ⟨rfl,fun i => by change (if Nat.succ i = 0 then 0 else 1) = (1 : ℕ); simp,
    fun j => by change (if 0 = Nat.succ j then 0 else 1) = (1 : ℕ); simp,
    fun i j => by
      change ℕ at i j
      change (if Nat.succ i = Nat.succ j then 0 else 1) = (if i = j then 0 else 1 : ℕ)
      simp⟩

theorem diagonal (d : BasicProof H equations) (x : Term Γ N) :
    BasicProof H (isZero (testEqual x x)) := by
  let i : Term (N::Γ) N := .var .here
  let p := isZero (testEqual i i)
  have e : BasicProof H (.all N p) := by
    apply Proof.induction p (.inr (.matrix (.eq _ _)))
    · exact d.left
    have r : BasicProof (up H N) (.eq (testEqual i.succ i.succ) (testEqual i i)) :=
      (d.right.right.right.atNew).spec i
    exact r.add.trans first
  exact e.spec x

def Bad (x y : Term Γ N) : Form Γ :=
  .and (isZero (testEqual x y)) (Form.eq x y).neg

theorem two_congr (c : Term Γ (low 2)) {x' y' : Term Γ N}
    (a : BasicProof H (.eq x x')) (b : BasicProof H (.eq y y')) :
    BasicProof H (.eq (c.two x y) (c.two x' y')) :=
  ((a.arg (n := 0) (t := R) c).fn (n := 0) (t := N) y).trans
    (b.arg (n := 0) (t := N) (app 0 R c x'))

theorem test_congr {x' y' : Term Γ N}
    (a : BasicProof H (.eq x x')) (b : BasicProof H (.eq y y')) :
    BasicProof H (.eq (testEqual x y) (testEqual x' y')) :=
  two_congr (bin (fun i j => if i = j then 0 else 1)
    (Primrec.ite (Primrec.eq.comp Primrec.fst Primrec.snd) (Primrec.const 0) (Primrec.const 1))) a b

private theorem bad_positive (d : BasicProof H equations) (b : BasicProof H (Bad x y)) :
    BasicProof H (.and (isZero x).neg (isZero y).neg) := by
  apply Proof.conj
  · apply Proof.intro
    have hy : BasicProof (isZero x::H) (isZero y).neg :=
      .intro (.mp b.right.add.add ((Proof.add first).trans (Proof.sym first)))
    have eq : BasicProof (isZero x::H) (.eq (testEqual x y) one) := by
      have r : BasicProof (isZero x::H) (.eq (testEqual zero (prev y).succ) one) :=
        (d.right.right.left.spec (prev y)).add
      have a : BasicProof (isZero x::H) (.eq x zero) := first
      exact (test_congr a (pred_inverse hy).sym).trans r
    exact .mp one_ne_zero (eq.sym.trans b.left.add)
  · apply Proof.intro
    have hx : BasicProof (isZero y::H) (isZero x).neg :=
      .intro (.mp b.right.add.add (Proof.trans first (Proof.sym (Proof.add first))))
    have r : BasicProof (isZero y::H) (.eq (testEqual (prev x).succ zero) one) :=
      (d.right.left.spec (prev x)).add
    have a : BasicProof (isZero y::H) (.eq y zero) := first
    have eq : BasicProof (isZero y::H) (.eq (testEqual x y) one) := by
      exact (test_congr (pred_inverse hx).sym a).trans r
    exact .mp one_ne_zero (eq.sym.trans b.left.add)

private theorem bad_congr {x' y' : Term Γ N}
    (a : BasicProof H (.eq x' x)) (b : BasicProof H (.eq y' y))
    (c : BasicProof H (Bad x y)) : BasicProof H (Bad x' y') :=
  .conj ((test_congr a b).trans c.left)
    (.intro (.mp c.right.add (a.sym.add.trans (Proof.trans first b.add))))

private theorem bad_prev (d : BasicProof H equations)
    (b : BasicProof H (Bad x y)) : BasicProof H (Bad (prev x) (prev y)) := by
  have h := bad_positive d b
  have c := bad_congr (pred_inverse h.left) (pred_inverse h.right) b
  have t : BasicProof H (.eq (testEqual ((prev x).wk.subst (plug (prev y))).succ (prev y).succ)
      (testEqual ((prev x).wk.subst (plug (prev y))) (prev y))) :=
    (d.right.right.right.spec (prev x)).spec (prev y)
  rw [Term.drop_wk] at t
  exact .conj (t.sym.trans c.left)
    (.intro (.mp c.right.add (Proof.arg (n := 0) (t := N) first (.prim 0 Nat.succ Primrec.succ))))

theorem no_bad (d : BasicProof H equations) (b : BasicProof H (Bad x y)) :
    BasicProof H .bot := by
  let n : Term (N::Γ) N := .var .here
  let p := Bad (descendBy x.wk n) (descendBy y.wk n)
  have t : BasicProof H (.all N p) := by
    apply Proof.induction p (.inr (.matrix (.and (.eq _ _) (.imp (.eq _ _) .bot))))
    · change BasicProof H (Bad (descendBy (x.wk.subst (plug zero)) zero)
        (descendBy (y.wk.subst (plug zero)) zero))
      rw [Term.drop_wk,Term.drop_wk]
      exact bad_congr (descend_zero x) (descend_zero y) b
    · change BasicProof _ (Bad (descendBy (x.wk.subst advance) n.succ)
        (descendBy (y.wk.subst advance) n.succ))
      rw [wk_advance,wk_advance]
      exact bad_congr (descend_next x.wk n) (descend_next y.wk n)
        (bad_prev (d.wk N).add first)
  have e : BasicProof H (Bad (descendBy (x.wk.subst (plug x)) x)
      (descendBy (y.wk.subst (plug x)) x)) := t.spec x
  rw [Term.drop_wk,Term.drop_wk] at e
  exact .mp (bad_positive d e).left (descend_self x)

theorem compare_of_equations (d : BasicProof H equations) (x y : Term Γ N) :
    BasicProof H ((isZero (testEqual x y)).iff (.eq x y)) := by
  apply Proof.conj
  · exact .intro (.classical (no_bad d.add.add (.conj (Proof.add first) first)))
  · exact .intro ((test_congr (.refl x) (Proof.sym first)).trans (diagonal d.add x))

theorem comparison_of_equations (d : BasicProof H equations) : BasicProof H comparison :=
  .gen (.gen (compare_of_equations ((d.wk N).wk N) _ _))

theorem compares_of_equations (d : BasicProof H equations) : Compares H :=
  compares_of_comparison (comparison_of_equations d)

end Idempotent_Ultrafilters.Higher.Fc.SmallSearch
