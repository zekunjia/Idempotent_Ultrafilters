module

public import Idempotent_Ultrafilters.GalvinDomain

/-!
# Uniform stem witnesses for a Mathias dense set

The witness for a finite stem must retain the entire tail of the
reservoir past that stem. This turns the dense-set requirement into
a test on finite prefixes.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mathias

open ForcingName Set

variable {M : Set V}

def Fits (p : Condition M) (E : Set ℕ) := p.s ⊆ E ∧ E ⊆ p.s ∪ p.A

def Sweep (M : Set V) (D : V) (p : Condition M) :=
  ∀ t : Set ℕ, t ⊆ p.s → ∀ E ∈ reals M, E ⊆ p.A → E.Infinite →
    ∃ q : Condition M, code q ∈ D ∧ Fits q (t ∪ E)

def witnesses (M : Set V) (D : V) (A : Set ℕ) :=
  {u ∈ reals M | ∃ q : Condition M, code q ∈ D ∧ q.s = u ∧
    ∀ j ∈ A, (∀ i ∈ u, i < j) → j ∈ q.A}

def StrongSweep (M : Set V) (D : V) (p : Condition M) :=
  ∀ t : Set ℕ, t ⊆ p.s → Galvin.Accept M (witnesses M D p.A) t p.A

theorem from_witness {p : Condition M} {D : V} {t E : Set ℕ} (ht : t ⊆ p.s) (he : E ⊆ p.A)
    {n : ℕ} (hw : t ∪ (E ∩ Iio n) ∈ witnesses M D p.A) :
    ∃ q : Condition M, code q ∈ D ∧ Fits q (t ∪ E) := by
  obtain ⟨_,q,hq,eq,hu⟩ := hw
  refine ⟨q,hq,?_⟩
  unfold Fits
  rw [eq]
  refine ⟨union_subset_union_right t inter_subset_left,?_⟩
  rintro j (hj | hj)
  · exact Or.inl (Or.inl hj)
  by_cases h : j < n
  · exact Or.inl (Or.inr ⟨hj,h⟩)
  refine Or.inr (hu _ (he hj) ?_)
  rintro i (hi | hi)
  · exact p.lt i (ht hi) j (he hj)
  · exact lt_of_lt_of_le hi.2 (le_of_not_gt h)

theorem StrongSweep.sweep {D : V} {p : Condition M} (hs : StrongSweep M D p) : Sweep M D p := by
  intro t ht E hE he hi
  obtain ⟨_,hw⟩ := hs t ht E hE he hi
  exact from_witness ht he hw

end Idempotent_Ultrafilters.Universe.Mathias
