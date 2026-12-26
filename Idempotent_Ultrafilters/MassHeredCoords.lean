module

public import Idempotent_Ultrafilters.MassCoordinates
public import Idempotent_Ultrafilters.UniverseHeredSmallClosure

/-! # Hereditary countability of the mask and answer coordinates -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

variable {H : V}

theorem hered_coords (h : TransitiveZF N) (hc : InternalChoice N)
    (her : ∀ t ∈ H, HeredSmall N t) : ∀ j ∈ coords N H, HeredSmall N j := by
  intro j hj
  rcases mem_coords.mp hj with ⟨i,rfl⟩|⟨g,hg,t,ht,rfl⟩
  · exact (HeredSmall.omega h).down (nat_mem_omega i)
  obtain ⟨mg,sg⟩ := mem_masks.mp hg
  exact HeredSmall.pair h hc (HeredSmall.of_omega_subset h mg sg) (her t ht)

end Idempotent_Ultrafilters.Universe.Mass
