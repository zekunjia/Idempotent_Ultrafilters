module

public import Idempotent_Ultrafilters.MassCutCode
public import Idempotent_Ultrafilters.UniverseSetTerms
public import Idempotent_Ultrafilters.UniverseReadAt

/-! # Approximation by a ground algebra of events -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

open scoped symmDiff

/-- No quotient by null distance is taken. Each sequence is used through
its own graph and the preorder can have equivalent distinct conditions. -/
def Stable (w : V → ℝ) (s : V) : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, ∀ i ≥ n, ∀ j ≥ n, w (readAt s i ∆ readAt s j) < frac 1 k

def Stream (C : V) (w : V → ℝ) (s : V) : Prop :=
  s = omegaGraph (readAt s) ∧ (∀ i, readAt s i ∈ C) ∧ Stable w s

structure Algebra (M : Set V) (X C : V) : Prop where
  space : X ∈ M
  family : C ∈ M
  univ : X ∈ C
  sub : ∀ A ∈ C, A ⊆ X
  diff : ∀ A ∈ C, ∀ B ∈ C, A \ B ∈ C
  join : ∀ A ∈ C, ∀ B ∈ C, A ∪ B ∈ C

end Idempotent_Ultrafilters.Universe.Mass
