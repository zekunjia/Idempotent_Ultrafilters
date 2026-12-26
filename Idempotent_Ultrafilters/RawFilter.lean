module

public import Idempotent_Ultrafilters.RawReservoir
public import Idempotent_Ultrafilters.RawConstant

/-! # The reservoir filter as a family of reals in the extension -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

theorem reservoir_family (h : TransitiveZF M) {G : Set (Reservoir M)} (hg : IsFilter G) :
    family (genericFamily G) ∈ (reservoirSite h).ext G := by
  have e : ZFSet.range (fun p : G => (reservoirSite h).code p.val) =
      family (genericFamily G) := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_range,mem_family_iff]
    exact ⟨fun ⟨p,he⟩ => ⟨_,⟨p.val,p.property,rfl⟩,he⟩,
      fun ⟨_,⟨p,hp,rfl⟩,he⟩ => ⟨⟨p,hp⟩,he⟩⟩
  rw [← e]
  exact (reservoirSite h).generic_mem h hg

end Idempotent_Ultrafilters.Universe
