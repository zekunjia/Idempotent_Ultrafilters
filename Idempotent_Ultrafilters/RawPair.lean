module

public import Idempotent_Ultrafilters.RawUltrafilter
public import Idempotent_Ultrafilters.RawChoice
public import Idempotent_Ultrafilters.RawFullChoice
public import Idempotent_Ultrafilters.RawNested
public import Idempotent_Ultrafilters.RawOrdinals
public import Idempotent_Ultrafilters.RawMinimal

/-! # A common generic family over a real-preserving pair -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

theorem Site.preserve_cover {P : Type} [Preorder P] (S : Site M P)
    (h : TransitiveZF M) {G : Set P} (hg : S.GroundGeneric G) (ht : Cover M) :
    Cover (S.ext G) :=
  S.cover h hg.1 (S.generic_extension h hg) ht (fun ho => ho.upward)

/-- Dependent choice in the lower extension follows from the transfer
of coded sequences. No enumeration of its collection of names is used. -/
theorem adjoin_pair (hM : TransitiveZF M) (hN : TransitiveZF N) (hs : M ⊆ N)
    (he : reals M = reals N) (ht : Cover M) (hc : InternalChoice N)
    {G : Set (Reservoir N)} (hg : Generic G) :
    ∃ H : Set (Reservoir M), Generic H ∧ genericFamily H = genericFamily G ∧
      Adjoins M ((reservoirSite hM).ext H) (genericFamily G) ∧
      Adjoins N ((reservoirSite hN).ext G) (genericFamily G) ∧
      (reservoirSite hM).ext H ⊆ (reservoirSite hN).ext G ∧
      Cover ((reservoirSite hM).ext H) ∧ DependentChoice ((reservoirSite hM).ext H) ∧
      InternalChoice ((reservoirSite hN).ext G) := by
  obtain ⟨H,hh,eq,inc⟩ := nested hM hN hs he hg
  have a := hh.adjoins hM (ht.dependentChoice hM hN hc hs he)
  rw [eq] at a
  have b := hg.adjoins hN (hc.dependentChoice hN)
  have cov := (reservoirSite hM).preserve_cover hM (hh.ground hM) ht
  have ac := (reservoirSite hN).full_choice hN hg.1 b.zf hc
  exact ⟨H,hh,eq,a,b,inc,cov,cov.dependentChoice a.zf b.zf ac inc
    (a.same.symm.trans (he.trans b.same)),ac⟩

end Idempotent_Ultrafilters.Universe
