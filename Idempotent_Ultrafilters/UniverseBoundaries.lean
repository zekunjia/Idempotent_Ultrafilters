module

public import Idempotent_Ultrafilters.UniverseRealChoice
public import Idempotent_Ultrafilters.UniverseRelation
public import Idempotent_Ultrafilters.UniverseLeast
public import Idempotent_Ultrafilters.UniverseExtension

/-! # Choice boundaries in a real-preserving pair of universes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

theorem OrdersReals.realChoice (ho : OrdersReals M) (h : TransitiveZF M) : RealChoice M := by
  obtain ⟨L,hl,hw⟩ := ho
  exact hw.picks h (reals_mem h) hl

theorem Cover.choice (ht : Cover M) (h : TransitiveZF M)
    (hc : RealChoice M) : InternalChoice M :=
  ((ht.tagged h).relationChoice h hc).internalChoice h

theorem Cover.no_order (ht : Cover M) (h : TransitiveZF M) (hn : ¬ HasIdempotent M) :
    ¬ RealChoice M ∧ ¬ OrdersReals M :=
  ⟨fun hc => no_choice h hn (ht.choice h hc),
    fun ho => no_choice h hn (ht.choice h (ho.realChoice h))⟩

theorem Cover.boundaries (ht : Cover M) (ht' : Cover N) (hM : TransitiveZF M)
    (hN : TransitiveZF N) (hs : M ⊆ N) (he : reals M = reals N)
    (ho : OrdersReals N) (hf : HasFree M) (hn : ¬ HasIdempotent M) :
    DependentChoice M ∧ ¬ RealChoice M ∧ ¬ OrdersReals M ∧ HasWitness M ∧
      InternalChoice N ∧ HasWitness N ∧ HasIdempotent N ∧
      ∃ D, family D ∈ N ∧ family D ∉ M ∧ Mixed.FreeOn (reals N) D ∧
        Mixed.IdempotentOn (reals N) D ∧ ¬ Mixed.AvoidsOn (reals N) D ∧
        ¬ Mixed.ParameterFreeOn (reals N) D ∧
        ∀ w, family w ∈ M → ¬ Mixed.DefinableOn (reals N) w D := by
  have hc := ht'.choice hN (ho.realChoice hN)
  obtain ⟨_,hw,hw',hi,e⟩ := separation_transfer hM hN hs he hc hf hn
  obtain ⟨hnr,hno⟩ := ht.no_order hM hn
  exact ⟨ht.dependentChoice hM hN hc hs he,hnr,hno,hw,hc,hw',hi,e⟩

end Idempotent_Ultrafilters.Universe
