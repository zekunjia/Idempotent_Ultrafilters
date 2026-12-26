module

public import Idempotent_Ultrafilters.MassCoordinates
public import Idempotent_Ultrafilters.MassSupported
public import Idempotent_Ultrafilters.MassCompact

/-! # Coordinate algebras with an active set of answer labels -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

abbrev world (M : Set V) (H : V) := internalPower M (coords M H)

abbrev active (M : Set V) (H B : V) := supported M (coords M H) (coords M B)

def Invariant (M : Set V) (H B : V) (w : V → ℝ) :=
  ∀ g ∈ masks M, ∀ A ∈ active M H B, w (inverse (world M H) (turn M H g) A) = w A

variable {H B : V}

theorem world_mem (h : TransitiveZF M) (mh : H ∈ M) : world M H ∈ M :=
  internalPower_mem h (coords_mem h mh)

theorem active_alg (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M) :
    Algebra M (world M H) (active M H B) :=
  supported_alg h (coords_mem h mh) (coords_mem h mb)

end Idempotent_Ultrafilters.Universe.Mass
