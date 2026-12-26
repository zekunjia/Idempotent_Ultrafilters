module

public import Idempotent_Ultrafilters.CollapseSite

/-! # A universe formulation of a strongly inaccessible cut -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

/-- A transitive inner universe, closed under families in the ambient
model indexed by one of its elements. The ordinal height is K. -/
structure InaccessibleCut (M D : Set V) (K : V) : Prop where
  core : TransitiveZF D
  part : D ⊆ M
  internal : ∃ d ∈ M, ∀ x, x ∈ d ↔ x ∈ D
  height : K ∈ M
  ordinal : K.IsOrdinal
  ordinals : ∀ x, x ∈ K ↔ x ∈ D ∧ x.IsOrdinal
  closed : ∀ A ∈ D, ∀ f ∈ M, Functional f →
    (∀ z ∈ f, ∃ a ∈ A, ∃ b ∈ D, z = ZFSet.pair a b) → f ∈ D

end Idempotent_Ultrafilters.Universe
