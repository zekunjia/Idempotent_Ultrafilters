module

public import Idempotent_Ultrafilters.RawRecover
public import Idempotent_Ultrafilters.UniverseMarginals
public import Idempotent_Ultrafilters.TwoStep

/-! # From recovery for one extension to an internal ideal -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

open Binary

variable {h : TransitiveZF M} {G : Set (Reservoir M)}

theorem RecoversAll.endpoint (hr : RecoversAll h G)
    (hc : DependentChoice M) (hg : Generic G)
    (hi : HasIdempotent ((reservoirSite h).ext G)) : ∃ y, EndpointName h y := by
  obtain ⟨x,hx⟩ := (uniform_iff h hc hg).mp hi
  obtain ⟨hu,hi'⟩ := (hx.2 G hg).2
  obtain ⟨a,ha,fa,ea⟩ := hr _ (projected_mem h hx.1 hg (low_mem h)) (low_free h hu hi')
  obtain ⟨b,hb,fb,eb⟩ := hr _ (projected_mem h hx.1 hg (high_mem h)) (high_free h hu)
  obtain ⟨p,hp,hpa⟩ := recover_condition h hx.1 hg (low_mem h) ha ea
  obtain ⟨q,hq,hqb⟩ := recover_condition h hx.1 hg (high_mem h) hb eb
  obtain ⟨r,_,rp,rq⟩ := hg.1.common hp hq
  exact normalize h hc hx.1 ha hb fa fb r (fun H hh hmem =>
    ⟨(hx.2 H hh).2,hpa H hh (hh.1.upward hmem rp),hqb H hh (hh.1.upward hmem rq)⟩)

theorem RecoversAll.ideal (hr : RecoversAll h G) (hm : M.Countable)
    (hc : DependentChoice M) (hg : Generic G)
    (hi : HasIdempotent ((reservoirSite h).ext G)) : ∃ J, EndpointIdeal M J := by
  obtain ⟨y,hy⟩ := hr.endpoint hc hg hi
  exact ⟨_,hy.ideal hm⟩

/-- Recovery is needed for just one filter. Invariance transfers the
conclusion to every other generic extension of the same ground. -/
theorem RecoversAll.exclusion (hr : RecoversAll h G) (hm : M.Countable)
    (hc : DependentChoice M) (hg : Generic G) (hn : ¬ ∃ J, EndpointIdeal M J)
    {H : Set (Reservoir M)} (hh : Generic H) :
    ¬ HasIdempotent ((reservoirSite h).ext H) :=
  fun hi => hn (hr.ideal hm hc hg ((generic_invariance h hc hh hg).mp hi))

theorem RecoversAll.separation (hr : RecoversAll h G) (hm : M.Countable)
    (hc : DependentChoice M) (hg : Generic G) (ht : Cover M)
    (hn : ¬ ∃ J, EndpointIdeal M J) {H : Set (Reservoir M)} (hh : Generic H) :
    ∃ N : Set V, N.Countable ∧ SeparationPair ((reservoirSite h).ext H) N (genericFamily H) := by
  have ha := hh.adjoins h hc
  exact separation_pair ha.zf (((reservoirSite h).names_countable hm).image _) (hh.dc h hc)
    ((reservoirSite h).preserve_cover h (hh.ground h) ht)
    (hr.exclusion hm hc hg hn hh) ha.added ha.selective.1

end Idempotent_Ultrafilters.Universe
