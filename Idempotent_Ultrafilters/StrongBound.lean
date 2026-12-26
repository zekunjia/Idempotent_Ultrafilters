module

public import Idempotent_Ultrafilters.CutSmall
public import Idempotent_Ultrafilters.CutBooks

/-! # Regular strong limits using internal covering maps -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

def BelowSize (M : Set V) (K X : V) :=
  ∃ a ∈ K, ∃ f ∈ M, Functional f ∧ ∀ x ∈ X, ∃ i ∈ a, ZFSet.pair i x ∈ f

structure StrongLimit (M : Set V) (K : V) : Prop where
  mem : K ∈ M
  ordinal : K.IsOrdinal
  infinite : ZFSet.omega ∈ K
  regular : ∀ a ∈ K, ∀ f ∈ M, Functional f →
    ∃ b ∈ K, ∀ i ∈ a, ∀ j ∈ K, ZFSet.pair i j ∈ f → j ∈ b
  strong : ∀ a ∈ K, ∀ X ∈ M, (∀ x, x ∈ X ↔ x ∈ M ∧ x ⊆ a) → BelowSize M K X

end Idempotent_Ultrafilters.Universe
