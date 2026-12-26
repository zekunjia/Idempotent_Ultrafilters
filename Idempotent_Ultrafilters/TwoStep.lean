module

public import Idempotent_Ultrafilters.OrderContinuum

/-! # Two successive extensions and their precise separation criterion -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

/-- A statement about the two universes, specifying the particular
ultrafilter used in both. -/
structure SeparationPair (M N : Set V) (U : Mixed.Family) : Prop where
  lower : TransitiveZF M
  upper : TransitiveZF N
  includes : M ⊆ N
  reals_eq : reals M = reals N
  ordinals_eq : ∀ x : V, x.IsOrdinal → (x ∈ N ↔ x ∈ M)
  dependent : DependentChoice M
  no_order : ¬ OrdersReals M
  choice : InternalChoice N
  continuum : ContinuumHypothesis N
  contains : family U ∈ M
  free : Mixed.FreeOn (reals M) U
  no_idempotent : ¬ HasIdempotent M
  has_idempotent : HasIdempotent N
  avoids : Mixed.AvoidsOn (reals N) U
  all_new : ∀ D, family D ∈ N → Mixed.FreeOn (reals N) D → Mixed.IdempotentOn (reals N) D →
    family D ∉ M ∧ ¬ Mixed.AvoidsOn (reals N) D ∧ ¬ Mixed.ParameterFreeOn (reals N) D ∧
    ∀ w, family w ∈ M → ¬ Mixed.DefinableOn (reals N) w D

theorem SeparationPair.witness {U : Mixed.Family} (hp : SeparationPair M N U) :
    HasWitness N :=
  ⟨U,hp.includes hp.contains,hp.reals_eq ▸ hp.free,hp.avoids⟩

theorem separation_pair (h : TransitiveZF M) (hm : M.Countable)
    (hc : DependentChoice M) (ht : Cover M) (hn : ¬ HasIdempotent M)
    {U : Mixed.Family} (hu : family U ∈ M) (hf : Mixed.FreeOn (reals M) U) :
    ∃ N : Set V, N.Countable ∧ SeparationPair M N U := by
  obtain ⟨N,hnc,hN,hs,he,ho,ha,ch⟩ := ch_extension h hm hc ht
  refine ⟨N,hnc,h,hN,hs,he,ho,hc,(ht.no_order h hn).2,ha,ch,hu,hf,hn,ha.idempotent hN,
    (transfer h hs he hn hu hf).2.2.2,?_⟩
  intro D hd hfd hi
  obtain ⟨hold,hna⟩ := (contrast h hs he hn ⟨U,hu,hf⟩).2 D hd hfd hi
  exact ⟨hold,hna,not_defined_from_old h he hn hfd hi⟩

/-- Only the exclusion in the first extension is left as an explicit
condition. Neither an extension model nor a domain of names is supplied. -/
theorem two_step (h : TransitiveZF M) (hm : M.Countable)
    (hc : DependentChoice M) (ht : Cover M) (p : Reservoir M) :
    ∃ G, Generic G ∧ p ∈ G ∧
      let K := (reservoirSite h).ext G
      Adjoins M K (genericFamily G) ∧ DependentChoice K ∧
        (¬ HasIdempotent K ↔ ∃ N : Set V, N.Countable ∧ SeparationPair K N (genericFamily G)) := by
  obtain ⟨G,hg,hp,hn,ha⟩ := adjoin h hm hc p
  have hd := hg.dc h hc
  exact ⟨G,hg,hp,ha,hd,fun hi => separation_pair ha.zf hn hd
    ((reservoirSite h).preserve_cover h (hg.ground h) ht) hi ha.added ha.selective.1,
    fun ⟨_,_,hs⟩ => hs.no_idempotent⟩

end Idempotent_Ultrafilters.Universe
