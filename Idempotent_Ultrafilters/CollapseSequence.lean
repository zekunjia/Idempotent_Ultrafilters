module

public import Idempotent_Ultrafilters.SequenceSeparation
public import Idempotent_Ultrafilters.CollapseLeastExtension

/-!
# Two arbitrary generic filters over a least real-preserving inner model

The first extension adjoins a selective ultrafilter and contains no free
idempotent. In the second, end extension of unrestricted countable real
sequences restores choice. Both filters are arbitrary, not chosen to meet
additional requirements beyond ground genericity.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M N D W : Set V} {K : V} {G : Set (P K)}

theorem first_zf (n : LeastRealModel W N) {F : Set (Reservoir N)} (hf : Generic F) :
    TransitiveZF ((reservoirSite n.zf).ext F) :=
  (reservoirSite n.zf).generic_extension n.zf (hf.ground n.zf)

theorem least_two_step (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (n : LeastRealModel ((site h e.height).ext G) N)
    {F : Set (Reservoir N)} (hf : Generic F)
    {H : Set (SequenceSite.P ((reservoirSite n.zf).ext F)
      (family (reals ((reservoirSite n.zf).ext F))))}
    (hh : (SequenceSite.realSite (first_zf n hf)).GroundGeneric H) :
    let A := (reservoirSite n.zf).ext F
    let T := (SequenceSite.realSite (first_zf n hf)).ext H
    A.Countable ∧ Adjoins N A (genericFamily F) ∧ T.Countable ∧
      SeparationPair A T (genericFamily F) := by
  obtain ⟨count,adj,dc,cov,_,no,_⟩ := least_extension e h hm hc hg n hf
  exact ⟨count,adj,((SequenceSite.realSite (first_zf n hf)).names_countable count).image _,
    SequenceSite.separation_pair adj.zf dc cov no adj.added adj.selective.1 hh⟩

end Idempotent_Ultrafilters.Universe.Collapse
