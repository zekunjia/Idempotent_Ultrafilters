module

public import Idempotent_Ultrafilters.PlainRelative
public import Idempotent_Ultrafilters.RawAlignment

/-! # Countable membership structures with two marked reals

The domain is all of ℕ. A second code identifies the finite ordinals
inside the structure; the marks specify the complete predecessor sets
of the two distinguished elements.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.BasisStructure

open ForcingName

variable {n : ℕ}

def edge (r : Set ℕ) (i j : ℕ) := Bases.cell i j ∈ r

def Extensional (r : Set ℕ) :=
  ∀ i j, (∀ k, edge r k i ↔ edge r k j) → i = j

def Numerals (r : Set ℕ) (f : ℕ → ℕ) :=
  ∀ n i, edge r i (f n) ↔ ∃ m < n, f m = i

def Names (r : Set ℕ) (f : ℕ → ℕ) (x : ℕ) (X : Set ℕ) :=
  ∀ i, edge r i x ↔ ∃ n ∈ X, f n = i

def sat (r : Set ℕ) : {n : ℕ} → Formula n → (Fin n → ℕ) → Prop
  | _, .eq i j, e => e i = e j
  | _, .mem i j, e => edge r (e i) (e j)
  | _, .neg a, e => ¬ sat r a e
  | _, .and a b, e => sat r a e ∧ sat r b e
  | _, .ex a, e => ∃ x, sat r a (Fin.cons x e)

def Represents (M : Set V) (φ : Formula 2) (X Y : Set ℕ) :=
  ∃ r ∈ reals M, WellFounded (edge r) ∧ Extensional r ∧
    ∃ f, MapCode M f ∧ Numerals r f ∧ ∃ x y, Names r f x X ∧ Names r f y Y ∧
      sat r φ (Fin.cons x (Fin.cons y Fin.elim0))

theorem sat_map {r : Set ℕ} {f : ℕ → V} (hi : Function.Injective f)
    (he : ∀ i j, edge r i j ↔ f i ∈ f j) (φ : Formula n) (e : Fin n → ℕ) :
    sat r φ e ↔ φ.sat (Set.range f) (f ∘ e) := by
  induction φ with
  | eq i j => exact hi.eq_iff.symm
  | mem i j => exact he _ _
  | neg _ ih => exact not_congr (ih e)
  | and _ _ ih jh => exact and_congr (ih e) (jh e)
  | ex a ih =>
    have shift (x : ℕ) : f ∘ Fin.cons x e = Fin.cons (f x) (f ∘ e) := by
      funext i
      cases i using Fin.cases <;> simp
    simp only [sat, Formula.sat, ih, shift]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨f x,⟨x,rfl⟩,hx⟩
    · rintro ⟨_,⟨x,rfl⟩,hx⟩
      exact ⟨x,hx⟩

end Idempotent_Ultrafilters.Universe.BasisStructure
