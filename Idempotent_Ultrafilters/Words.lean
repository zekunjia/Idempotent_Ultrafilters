module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Countable

/-! # Ordered finite sets and their sections -/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

abbrev Word := {s : Finset ℕ // s.Nonempty}
abbrev Mask := Set Word

def lo (s : Word) := s.val.min' s.property
def hi (s : Word) := s.val.max' s.property
def glue (s t : Word) : Word := ⟨s.val ∪ t.val, s.property.mono Finset.subset_union_left⟩
def sec (A : Mask) (s : Word) : Mask := {t | hi s < lo t ∧ glue s t ∈ A}

theorem lo_le_hi (s : Word) : lo s ≤ hi s :=
  Finset.min'_le _ _ (s.val.max'_mem s.property)

theorem lo_glue {s t : Word} (h : hi s < lo t) : lo (glue s t) = lo s := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_union_left _ (s.val.min'_mem s.property))
  · apply Finset.le_min'
    intro i hi'
    rcases Finset.mem_union.mp hi' with hm | hm
    · exact Finset.min'_le _ _ hm
    · exact (lo_le_hi s).trans (h.le.trans (Finset.min'_le _ _ hm))

theorem hi_glue {s t : Word} (h : hi s < lo t) : hi (glue s t) = hi t := by
  apply le_antisymm
  · apply Finset.max'_le
    intro i hi'
    rcases Finset.mem_union.mp hi' with hm | hm
    · exact (Finset.le_max' _ _ hm).trans (h.le.trans (lo_le_hi t))
    · exact Finset.le_max' _ _ hm
  · exact Finset.le_max' _ _ (Finset.mem_union_right _ (t.val.max'_mem t.property))

theorem glue_assoc (s t u : Word) : glue (glue s t) u = glue s (glue t u) :=
  Subtype.ext (Finset.union_assoc _ _ _)

def mx (C : Set ℕ) : Mask := hi ⁻¹' C
def mn (C : Set ℕ) : Mask := lo ⁻¹' C

end Idempotent_Ultrafilters.Words
