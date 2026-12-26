module

public import Idempotent_Ultrafilters.UniverseCatalogue

/-!
# The pair-and-union hull of a domain of names

The levels bound the number of successive construction steps. Taking
their union suffices because both operations have finite arity.
Heredity and countability refer to the names, not the sets of labels or
the sizes of branching types.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.ForcingName

open Set

universe u

variable {P : Type u} [Preorder P]

def hullLevel (D : Set (Name P)) : ℕ → Set (Name P)
  | 0 => D
  | n+1 =>
    let E := hullLevel D n
    E ∪ (Name.union '' E ∪ Function.uncurry Name.pair '' (E ×ˢ E))

def hull (D : Set (Name P)) : Set (Name P) := ⋃ n, hullLevel D n

variable {D : Set (Name P)} {x y : Name P}

theorem hullLevel_mono (D : Set (Name P)) : Monotone (hullLevel D) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  rw [hullLevel]
  exact Or.inl hx

theorem hull_start (hx : x ∈ D) : x ∈ hull D :=
  mem_iUnion.mpr ⟨0,by rwa [hullLevel]⟩

theorem hull_pair (hx : x ∈ hull D) (hy : y ∈ hull D) : Name.pair x y ∈ hull D := by
  obtain ⟨m,hm⟩ := mem_iUnion.mp hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hy
  refine mem_iUnion.mpr ⟨max m n + 1,?_⟩
  rw [hullLevel]
  exact Or.inr (Or.inr ⟨(x,y),⟨hullLevel_mono D (le_max_left m n) hm,
    hullLevel_mono D (le_max_right m n) hn⟩,rfl⟩)

theorem hull_union (hx : x ∈ hull D) : Name.union x ∈ hull D := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  refine mem_iUnion.mpr ⟨n+1,?_⟩
  rw [hullLevel]
  exact Or.inr (Or.inl ⟨x,hn,rfl⟩)

theorem hull_induct {Q : Name P → Prop} (hd : ∀ x ∈ D, Q x)
    (hp : ∀ x y, Q x → Q y → Q (Name.pair x y)) (hu : ∀ x, Q x → Q (Name.union x)) :
    ∀ x ∈ hull D, Q x := by
  intro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  clear hx
  induction n generalizing x with
  | zero => rw [hullLevel] at hn; exact hd _ hn
  | succ n ih =>
    rw [hullLevel] at hn
    rcases hn with hx | ⟨x,hx,rfl⟩ | ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    · exact ih _ hx
    · exact hu _ (ih _ hx)
    · exact hp _ _ (ih _ hx) (ih _ hy)

theorem hull_hereditary (hd : Hereditary D) : Hereditary (hull D) := by
  have aux (n : ℕ) : Hereditary (hullLevel D n) := by
    induction n with
    | zero => rwa [hullLevel]
    | succ n ih =>
      rw [hullLevel]
      intro z hz i
      apply Or.inl
      rcases hz with hx | ⟨x,hx,rfl⟩ | ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      · exact ih _ hx i
      · exact ih _ (ih _ hx i.1) i.2.1
      · rcases i with ⟨⟨_|_⟩,_⟩
        · exact hx
        · exact hy
  intro x hx i
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨n,aux n x hn i⟩

theorem hull_countable (hd : D.Countable) : (hull D).Countable := by
  apply countable_iUnion
  intro n
  induction n with
  | zero => rwa [hullLevel]
  | succ n ih =>
    rw [hullLevel]
    exact ih.union ((ih.image _).union ((ih.prod ih).image _))

end Idempotent_Ultrafilters.ForcingName
