module

public import Idempotent_Ultrafilters.ArrayObstruction
public import Idempotent_Ultrafilters.ArrayTotal
public import Idempotent_Ultrafilters.ArrayRecordLogic
public import Idempotent_Ultrafilters.MassTagRegular
public import Idempotent_Ultrafilters.MassTagUpper
public import Idempotent_Ultrafilters.MassObserveSupply

/-! # No internal total coherent family in the constructible universe over the reals -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {K : V}

namespace Collapse

open RelativeL Mass.FiniteSearch.System

/-- Use every internally enumerated Boolean algebra of masks closed under
sections. Coherence concerns both original and section masks, whether
or not the section mask itself belongs to the algebra. -/
theorem no_coherent_arrays {D : Set V} (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M)
    {G : Set (P K)} (hg : (site h e.height).GroundGeneric G) :
    let N := overReals ((site h e.height).ext G)
    ¬ ∃ R : Words.Family, Arrays.Internal N R ∧ Arrays.Total N R ∧ Words.Coherent R := by
  intro N
  rintro ⟨R,r,t,c⟩
  have hw := (models e h hc hg).outer
  obtain ⟨a,ma,compare⟩ := array_comparison e h hm hc hg R r c t
  obtain ⟨b,_,_⟩ := build_bundle e h hc hg hm R ma compare (univ_real hw) Set.infinite_univ
  obtain ⟨J,cl,ok,big⟩ := (b.reflects hm hc hg compare).cores hw
    (models e h hc hg).choice (b.regular hm hc hg r)
  exact big.not_ge (b.half hm hc hg r c t cl ok)

end Collapse

end Idempotent_Ultrafilters.Universe
