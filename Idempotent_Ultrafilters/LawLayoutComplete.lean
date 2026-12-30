module

public import Idempotent_Ultrafilters.LawLayoutShape
public import Idempotent_Ultrafilters.LawLayoutTests

/-!
# External completeness of literal layouts

The reconstruction is equality of the original terms, including tests at
all arguments and individual empty child slots. The external construction
does not assert that the three tables belong to a given inner model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout

open ForcingName Set
open scoped Classical

namespace External

variable (E : Encoding) (t : Law.Term)

def familyAt (i : ℕ) := E.test ((entry t i).getD t)

noncomputable def build : Layout (univ : Set V) :=
  ⟨shapeTable t,testsTable (familyAt E t),directoryTable⟩

theorem alive (i : ℕ) : (build E t).live i ↔ (entry t i).isSome = true := by
  change 3 ≤ opcode (code (shapeMatrix t)) i ↔ _
  rw [shape_op]
  cases entry t i <;> simp

theorem branch (i n : ℕ) : (build E t).target i n = Encoding.extend i n :=
  shape_port t i n

theorem test_at {i : ℕ} {s : Law.Term} (a : entry t i = some s) :
    (build E t).test i = s.test := by
  funext ⟨z,m⟩
  apply Bool.eq_iff_iff.mpr
  refine (reads_test (familyAt E t) z i m).trans ?_
  simpa only [familyAt,a,Option.getD_some] using E.correct s m z

private theorem term_ext {s u : Law.Term} (a : s.test = u.test) (b : s.child = u.child) :
    s = u := by
  cases s
  cases u
  simp only [Law.Term.test] at a
  simp only [Law.Term.child] at b
  cases a
  cases b
  rfl

theorem tree_at (s : Law.Term) : ∀ i, entry t i = some s → (build E t).tree i = s := by
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    intro i a
    apply term_ext ((root _ _).trans (test_at E t a))
    funext n
    have h : (build E t).live i := (alive E t i).mpr (by rw [a]; rfl)
    rw [child _ h,branch]
    have c := entry_next t a n
    cases e : s.child n with
    | none => simp [alive,c,e]
    | some u => simp [alive,c,e,ih u (Law.Term.child_lt e) _ (c.trans e)]

theorem realize : (build E t).live 0 ∧ (build E t).tree 0 = t :=
  ⟨(alive E t _).mpr rfl,tree_at E t t _ (entry_root t)⟩

end External

theorem exists_tree (t : Law.Term) :
    ∃ L : Layout (univ : Set V), L.live 0 ∧ L.tree 0 = t :=
  ⟨External.build arbitraryEncoding t,External.realize _ _⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout
