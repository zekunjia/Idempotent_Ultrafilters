module

public import Idempotent_Ultrafilters.UniverseCover
public import Idempotent_Ultrafilters.UniverseReplay
public import Idempotent_Ultrafilters.UniverseRoute

/-! # Dependent choice by transporting a sequence of real parameters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

/-- Transfer only the parameter sequence, not the sequence of arbitrary
objects. The latter is reconstructed by iteration in the smaller universe. -/
theorem Tagged.dependentChoice (ht : Tagged M) (hM : TransitiveZF M)
    (hN : TransitiveZF N) (hc : InternalChoice N) (hs : M ⊆ N)
    (he : reals M = reals N) : DependentChoice M := by
  intro A hA R hR hser a ha
  obtain ⟨g,hg,hu,hp⟩ := ht _ hA _ hR hser
  rw [he] at hp
  obtain ⟨s,r,hr,h0,hm,hstep⟩ := route_path hN hc (hs hA) (hs hR) (hs hg) hu hp ha
  have hgr := (arrays_iff hM hN he r).mpr hr
  exact ⟨s,replay hM hg hu hgr (hM.transitive hA (hm 0)) (fun i => (hstep i).2),
    h0,hm,fun i => (hstep i).1⟩

theorem Cover.dependentChoice (ht : Cover M) (hM : TransitiveZF M)
    (hN : TransitiveZF N) (hc : InternalChoice N) (hs : M ⊆ N)
    (he : reals M = reals N) : DependentChoice M :=
  (ht.tagged hM).dependentChoice hM hN hc hs he

end Idempotent_Ultrafilters.Universe
