module

public import Idempotent_Ultrafilters.RamseyRecovery
public import Idempotent_Ultrafilters.IdealIdempotent

/-! # An exact ground-model obstruction to separation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

/-- The right hand side makes no reference to generic filters. -/
theorem ramsey_criterion (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M)
    (hr : RamseyDomain M) (hu : UniformDomain M) {G : Set (Reservoir M)} (hg : Generic G) :
    HasIdempotent ((reservoirSite h).ext G) ↔ ∃ J, EndpointIdeal M J :=
  ⟨(ramsey_recovery h hm hc hr hu hg).ideal hm hc hg,
    fun ⟨_,hj⟩ => hj.realizes h hc hg⟩

theorem ramsey_separation (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M)
    (hr : RamseyDomain M) (hu : UniformDomain M) (ht : Cover M)
    (hn : ¬ ∃ J, EndpointIdeal M J) {G : Set (Reservoir M)} (hg : Generic G) :
    ∃ N : Set V, N.Countable ∧ SeparationPair ((reservoirSite h).ext G) N (genericFamily G) :=
  (ramsey_recovery h hm hc hr hu hg).separation hm hc hg ht hn hg

end Idempotent_Ultrafilters.Universe
