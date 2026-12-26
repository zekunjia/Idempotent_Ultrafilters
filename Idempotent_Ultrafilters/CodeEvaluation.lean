module

public import Idempotent_Ultrafilters.CodeGood
public import Idempotent_Ultrafilters.CodeHolds

/-! # Reading the defining formula of a name over its earlier names -/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

def Reads (r : Set ℕ) (E R : Set (Name ℕ × Name ℕ)) (s t : Name ℕ) : Prop :=
  t.form.Holds {u | Good r u ∧ L r u.level t.level}
    (fun x y => (x,y) ∈ E) (fun x y => (x,y) ∈ R) (s :: t.params)

variable {A : Type} {c : Ctx A} {r : A → Set ℕ} {E R : A → Set (Name ℕ × Name ℕ)}
  {s t : A → Name ℕ}

theorem D.reads (hr : S c r) (he : S c E) (hm : S c R) (hs : T c s) (ht : T c t) :
    D c fun a => Reads (r a) (E a) (R a) (s a) (t a) := by
  have test : D c fun a => ∃ U : Set (Name ℕ),
      (∀ u, u ∈ U ↔ Good (r a) u ∧ L (r a) u.level (t a).level) ∧
      ∃ φ : Form, ∃ l : List (Name ℕ), (t a).form = φ ∧ (t a).params = l ∧
        φ.Holds U (fun x y => (x,y) ∈ E a) (fun x y => (x,y) ∈ R a) (s a :: l) := by
    apply D.exSet
    have U := S.var (c := c) (α := Name ℕ)
    apply D.conj
    · apply D.all
      have u := T.var (c := c.set (Name ℕ)) (α := Name ℕ)
      exact (u.mem U.num).iff
        ((D.good hr.set.num u).conj (D.levels hr.set.num u ht.set.num))
    · apply D.ex
      apply D.ex
      have φ := T.var (c := c.set (Name ℕ)) (α := Form)
      have l := T.var (c := (c.set (Name ℕ)).num Form) (α := List (Name ℕ))
      exact (D.form ht.set.num.num φ.num).conj ((D.params ht.set.num.num l).conj
        (D.holds U.num.num he.set.num.num hm.set.num.num φ.num (hs.set.num.num.cons l)))
  apply test.congr
  intro a
  constructor
  · intro e
    exact ⟨{u | Good (r a) u ∧ L (r a) u.level (t a).level},fun _ => Iff.rfl,
      _,_,rfl,rfl,e⟩
  · rintro ⟨U,hu,_,_,rfl,rfl,e⟩
    have eq : U = {u | Good (r a) u ∧ L (r a) u.level (t a).level} := Set.ext hu
    rw [eq] at e
    exact e

end Idempotent_Ultrafilters.Constructible
