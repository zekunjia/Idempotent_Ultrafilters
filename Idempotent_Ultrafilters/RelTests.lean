module

public import Idempotent_Ultrafilters.RelSequence
public import Idempotent_Ultrafilters.RelGenCodeRule
public import Idempotent_Ultrafilters.RelClosure

/-! # Finitary predicates and internal families of tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

def Finitary (M : Set V) (u : Mixed.Family) :=
  ∃ k : ℕ, ∀ A ∈ reals M, ∀ B ∈ reals M,
    (∀ i < k, i ∈ A ↔ i ∈ B) → (A ∈ u ↔ B ∈ u)

end Idempotent_Ultrafilters.Universe.Rel
