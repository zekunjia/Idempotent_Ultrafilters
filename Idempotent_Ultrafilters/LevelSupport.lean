module

public import Idempotent_Ultrafilters.LevelMap
public import Mathlib.Data.Set.Finite.Lattice

/-! # Finite supports for names on a suborder -/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible.Name

variable {I : Type}

def support : Name I → Set I
  | .base i _ => {i}
  | .arg t u => t.support ∪ u.support

theorem support_finite (t : Name I) : t.support.Finite := by
  induction t with
  | base i _ => exact Set.finite_singleton i
  | arg _ _ ih jh => exact ih.union jh

theorem range_subtype {C : Set I} {t : Name I} :
    t ∈ Set.range (Name.map (Subtype.val : C → I)) ↔ t.support ⊆ C := by
  constructor
  · rintro ⟨s,rfl⟩
    induction s with
    | base i _ => exact Set.singleton_subset_iff.mpr i.property
    | arg _ _ ih jh => exact Set.union_subset ih jh
  · induction t with
    | base i φ =>
      intro hi
      exact ⟨base ⟨i,hi (Set.mem_singleton i)⟩ φ,rfl⟩
    | arg t u ih jh =>
      intro hs
      obtain ⟨a,rfl⟩ := ih (Set.subset_union_left.trans hs)
      obtain ⟨b,rfl⟩ := jh (Set.subset_union_right.trans hs)
      exact ⟨arg a b,rfl⟩

@[simp] theorem valid_subtype [LinearOrder I] {C : Set I} (t : Name C) :
    (t.map (Subtype.val : C → I)).Valid ↔ t.Valid :=
  valid_map (OrderEmbedding.subtype (· ∈ C)) t

end Idempotent_Ultrafilters.Constructible.Name
