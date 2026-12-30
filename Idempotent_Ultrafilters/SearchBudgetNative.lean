module

public import Idempotent_Ultrafilters.SearchBudgetKernel

/-!
# Native deductions from decision and strict unboundedness

The following inclusions use replacement only on numerical equations.
Neither proof needs the general translation of unrestricted derivations.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Budget

variable {Γ : Ctx} {H : List (Form Γ)} {p : Form Γ}

def statement (l : Syntax) : Form [] :=
  .all F (.imp (l.form (inputs .zero)) (.ex F (l.form (searches .zero))))

namespace Loops

open Strict

private theorem symm {x y : Term Γ N} (a : Fit x) (b : Fit y) (d : Derive H (.eq x y)) :
    Derive H (.eq y x) := by
  have h := Derive.replace num (.eq (.var .zero) x.wk)
    (.eq (.var num _) a.wk) a b d
  change Derive H (.eq x (x.wk.inst x)) → Derive H (.eq y (x.wk.inst y)) at h
  rw [Term.drop_wk,Term.drop_wk] at h
  exact h (.refl x a)

private theorem trans {x y z : Term Γ N} (a : Fit x) (b : Fit y) (c : Fit z)
    (d : Derive H (.eq x y)) (e : Derive H (.eq y z)) : Derive H (.eq x z) := by
  have h := Derive.replace num (.eq x.wk (.var .zero))
    (.eq a.wk (.var num _)) b c e
  change Derive H (.eq (x.wk.inst y) y) → Derive H (.eq (x.wk.inst z) z) at h
  rw [Term.drop_wk,Term.drop_wk] at h
  exact h d

private theorem congr {x y : Term Γ N} (b : Term (N::Γ) N)
    (a : Fit x) (c : Fit y) (f : Fit b) (d : Derive H (.eq x y)) :
    Derive H (.eq (b.inst x) (b.inst y)) := by
  have g : Fit (b.inst x) := f.subst (Map.single a)
  have h := Derive.replace num (.eq (b.inst x).wk b) (.eq g.wk f) a c d
  change Derive H (.eq ((b.inst x).wk.inst x) (b.inst x)) →
    Derive H (.eq ((b.inst x).wk.inst y) (b.inst y)) at h
  rw [Term.drop_wk,Term.drop_wk] at h
  exact h (.refl _ g)

theorem native (d : Kernel .loops H p) : Derive H p := by
  induction d with
  | hyp m f => exact .hyp m f
  | intro f _ i => exact .intro f i
  | mp _ _ i j => exact .mp i j
  | classical f _ i => exact .classical f i
  | left _ i => exact .left i
  | right _ i => exact .right i
  | gen s _ i => exact .gen s i
  | spec x s f _ i => exact .spec s x f i
  | witness x s f a _ i => exact .witness s x f a i
  | obtain s a _ _ i j => exact .obtain s i j
  | refl x a => exact .refl x a
  | sym a b _ i => exact symm a b i
  | trans a b c _ _ i j => exact trans a b c i j
  | congr b a c f _ i => exact congr b a c f i
  | eqn h => exact .conv (Eval.conv h)
  | nz => exact .nonzero .zero .zero
  | induct p f a _ _ i j => exact .induction p f a i j

/-- In the native three-sort calculus, discharge the one open choice
premise by its numerical, quantifier-free matrix. -/
theorem search : Derive [] (statement .loops) := by
  let u : Var [F] F := .zero
  have c : Short [F] := Short.nil.cons fn
  have i := Syntax.loops.valid c (inputs u)
  have m := Syntax.loops.valid (Short.cons (c.cons real) num) (matrix u)
  have a := Syntax.loops.valid c (select u)
  rw [Syntax.choice_exact] at a
  exact .gen fn (.intro i (.mp (.intro a (native (open_proof .loops c u)))
    (.ac _ (.imp (.eq ..) (.eq ..)) m)))

end Loops

namespace Combs

open SK

private theorem symm {x y : Term Γ N} (a : Fit x) (b : Fit y) (d : Derive H (.eq x y)) :
    Derive H (.eq y x) := by
  have h := Derive.replace (.eq (.var .zero) x.wk)
    (.eq (.refl (.var _)) (.refl a.wk)) a b d
  change Derive H (.eq x (x.wk.inst x)) → Derive H (.eq y (x.wk.inst y)) at h
  rw [Term.drop_wk,Term.drop_wk] at h
  exact h (.refl x a)

private theorem trans {x y z : Term Γ N} (a : Fit x) (b : Fit y) (c : Fit z)
    (d : Derive H (.eq x y)) (e : Derive H (.eq y z)) : Derive H (.eq x z) := by
  have h := Derive.replace (.eq x.wk (.var .zero))
    (.eq (.refl a.wk) (.refl (.var _))) b c e
  change Derive H (.eq (x.wk.inst y) y) → Derive H (.eq (x.wk.inst z) z) at h
  rw [Term.drop_wk,Term.drop_wk] at h
  exact h d

private theorem congr {x y : Term Γ N} (b : Term (N::Γ) N)
    (a : Fit x) (c : Fit y) (f : Fit b) (d : Derive H (.eq x y)) :
    Derive H (.eq (b.inst x) (b.inst y)) := by
  have g : Fit (b.inst x) := f.subst (Map.single a)
  have h := Derive.replace (.eq (b.inst x).wk b) (.eq (.refl g.wk) (.refl f)) a c d
  change Derive H (.eq ((b.inst x).wk.inst x) (b.inst x)) →
    Derive H (.eq ((b.inst x).wk.inst y) (b.inst y)) at h
  rw [Term.drop_wk,Term.drop_wk] at h
  exact h (.refl _ g)

theorem native (d : Kernel .combs H p) : Derive H p := by
  induction d with
  | hyp m f => exact .hyp m f
  | intro f _ i => exact .intro f i
  | mp _ _ i j => exact .mp i j
  | classical f _ i => exact .classical f i
  | left _ i => exact .left i
  | right _ i => exact .right i
  | gen s _ i => exact .gen i
  | spec x s f _ i => exact .spec x f i
  | witness x s f a _ i => exact .witness x f a i
  | obtain s a _ _ i j => exact .obtain a i j
  | refl x a => exact .refl x a
  | sym a b _ i => exact symm a b i
  | trans a b c _ _ i j => exact trans a b c i j
  | congr b a c f _ i => exact congr b a c f i
  | eqn h => exact .conv (Head.conv h)
  | nz => exact .nonzero .zero .zero
  | induct p f a _ _ i j => exact .induction p f a i j

/-- In the native combinatory calculus, discharge the one open choice
premise by its numerical, quantifier-free matrix. -/
theorem search : Derive [] (statement .combs) := by
  let u : Var [F] F := .zero
  have c : Short [F] := Short.nil.cons fn
  have i := Syntax.combs.valid c (inputs u)
  have m := Syntax.combs.valid (Short.cons (c.cons real) num) (matrix u)
  have a := Syntax.combs.valid c (select u)
  rw [Syntax.choice_exact] at a
  exact .gen (.intro i (.mp (.intro a (native (open_proof .combs c u)))
    (.ac _ (.imp (.eq ..) (.eq ..)) m)))

end Combs

end Idempotent_Ultrafilters.Higher.Lambda.Budget
