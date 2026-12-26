module

public import Idempotent_Ultrafilters.InternalGeneric
public import Idempotent_Ultrafilters.RealOrdinalHull

/-! # Countable presentations of generic witnesses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Board

def Covers (A B p H : V) :=
  H ⊆ A ∧ p ∈ H ∧
  (∀ r ∈ H, ∀ s ∈ A, s ⊆ r → s ∈ H) ∧
  (∀ r ∈ H, ∀ s ∈ H, ∃ t ∈ H, r ⊆ t ∧ s ⊆ t) ∧
  ∀ d ∈ B, ∃ r ∈ H, r ∈ d

def Reads (U H X : V) :=
  ∀ i ∈ ZFSet.omega, (i ∈ X ↔ ∃ r ∈ H, ZFSet.pair r i ∈ U)

def Admits (M : Set V) (A B p U X : V) :=
  ∃ H ∈ M, Covers A B p H ∧ Reads U H X

def Closed (M : Set V) (A B p U : V) :=
  ∀ X ∈ M, X ⊆ ZFSet.omega → ∀ H ∈ M, Covers A B p H →
    (∀ r ∈ H, ∃ J ∈ M, Covers A B p J ∧ Reads U J X ∧ r ∈ J) → Reads U H X

end Board

end Idempotent_Ultrafilters.Universe
