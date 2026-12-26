module

public import Idempotent_Ultrafilters.CollapseOverReals

/-! # A common first uncountable ordinal through the two extensions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName RelativeL

variable {M D : Set V} {K : V} {G : Set (P K)}

/-- The collapse height remains the first uncountable ordinal in the
least real model, after adjoining the selective ultrafilter, and after
adjoining an enumeration by the sequence forcing. -/
theorem over_reals_first (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    let N := overReals W
    let n := least_reals (models e h hc hg).outer
    FirstUncountable W K ∧ FirstUncountable N K ∧
    ∀ F : Set (Reservoir N), ∀ hf : Generic F,
      let A := (reservoirSite n.zf).ext F
      FirstUncountable A K ∧
      ∀ H, (SequenceSite.realSite (first_zf n hf)).GroundGeneric H →
        FirstUncountable ((SequenceSite.realSite (first_zf n hf)).ext H) K := by
  intro W N n
  have mo := models e h hc hg
  obtain ⟨l,_,first⟩ := over_reals e h hm hc hg
  have mk := (l.ord K e.ordinal).mpr mo.first.1
  have low := (first_uncountable_iff l.zf mo.outer l.sub l.same mk).mpr mo.first
  refine ⟨mo.first,low,?_⟩
  intro F hf A
  obtain ⟨_,ad,_,_,_,_,second⟩ := first F hf
  have mid := (first_uncountable_iff l.zf ad.zf ad.includes ad.same mk).mp low
  refine ⟨mid,fun H hh => ?_⟩
  have pair := (second H hh).2.1
  exact (first_uncountable_iff pair.lower pair.upper pair.includes pair.reals_eq mid.1).mp mid

end Idempotent_Ultrafilters.Universe.Collapse
