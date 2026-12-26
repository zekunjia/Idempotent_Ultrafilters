module

public import Idempotent_Ultrafilters.RawOpenFree
public import Idempotent_Ultrafilters.RawOpenIdem

/-! # Localization of free additive idempotents -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

def GoodAt (h : TransitiveZF M) (x : V) (G : Set (Reservoir M)) :=
  Mixed.FreeOn (reals M) (readFamily h x G) ∧ Mixed.IdempotentOn (reals M) (readFamily h x G)

theorem localize (h : TransitiveZF M) (hc : DependentChoice M)
    {G : Set (Reservoir M)} (hg : Generic G) {U : Mixed.Family}
    (hu : family U ∈ (reservoirSite h).ext G)
    (hf : Mixed.FreeOn (reals ((reservoirSite h).ext G)) U)
    (hi : Mixed.IdempotentOn (reals ((reservoirSite h).ext G)) U) :
    ∃ x ∈ M, readFamily h x G = U ∧ ∃ p ∈ G, ∀ H, Generic H → p ∈ H → GoodAt h x H := by
  obtain ⟨x,hx,he⟩ := ((reservoirSite h).mem_ext G _).mp hu
  have eq : readFamily h x G = U := by
    ext A
    change real A ∈ (reservoirSite h).value G x ↔ _
    rw [he,mem_family]
  have ht : OpenTest M (fun _ : Env 0 => GoodAt h x) :=
    (test_free h hc hx).and (test_idem h hc hx) h
  refine ⟨x,hx,eq,ht.stabilize hg ?_⟩
  unfold GoodAt
  rw [eq,(hg.adjoins h hc).same]
  exact ⟨hf,hi⟩

end Idempotent_Ultrafilters.Universe
