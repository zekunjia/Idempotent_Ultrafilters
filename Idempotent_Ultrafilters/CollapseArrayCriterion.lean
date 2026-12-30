module

public import Idempotent_Ultrafilters.ArrayExclusion
public import Idempotent_Ultrafilters.CollapseAvoid
public import Idempotent_Ultrafilters.CollapseLeastRegular
public import Idempotent_Ultrafilters.InternalIdealArrays
public import Idempotent_Ultrafilters.RamseyCriterion

/-! # The reservoir criterion and the array obstruction over the least real model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set RelativeL

variable {M D : Set V} {K : V} {G : Set (P K)}

/-- Freeness descends as an exclusion because the two inner models have the same reals. -/
theorem no_free_over_reals (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    ¬ HasFree (overReals ((site h e.height).ext G)) := by
  rintro ⟨U,hu,hf⟩
  have hw := (site h e.height).generic_extension h hg
  have n := least_reals hw
  refine no_inner_free e h hc hg ⟨U,n.least _ (RealModel.inner hw) hu,?_⟩
  rw [realInner.same_reals hw,← n.same]
  exact hf

/-- Apply the ideal criterion inside the least real model for every reservoir generic. -/
theorem criterion_over_reals (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let N := overReals ((site h e.height).ext G)
    let n := least_reals (models e h hc hg).outer
    ∀ F : Set (Reservoir N), Generic F →
      (HasIdempotent ((reservoirSite n.zf).ext F) ↔ ∃ J, EndpointIdeal N J) := by
  intro N n F hf
  have mo := models e h hc hg
  have hw : ((site h e.height).ext G).Countable := ((site h e.height).names_countable hm).image _
  have ram : RamseyDomain N := by
    intro X hX A ha hi
    simpa only [Set.empty_union] using
      over_reals_completely_ramsey e h hm hc hg X hX ∅ Set.finite_empty A ha hi
        (fun _ hi => hi.elim)
  exact ramsey_criterion n.zf (hw.mono n.sub)
    (n.dependent mo.outer (mo.choice.dependentChoice mo.outer)) ram
    (over_reals_uniform e h hm hc hg) hf

/-- An idempotent in the extension would give an endpoint ideal, hence a
coherent family of arrays in the ground. Only the array obstruction is used. -/
theorem no_idempotent_via_arrays (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let N := overReals ((site h e.height).ext G)
    let n := least_reals (models e h hc hg).outer
    ∀ F : Set (Reservoir N), Generic F → ¬ HasIdempotent ((reservoirSite n.zf).ext F) := by
  intro N n F hf bad
  have mo := models e h hc hg
  obtain ⟨J,hj⟩ := (criterion_over_reals e h hm hc hg F hf).mp bad
  exact no_coherent_arrays e h hm hc hg ⟨_,hj.arrays n.zf
    (n.dependent mo.outer (mo.choice.dependentChoice mo.outer))⟩

end Idempotent_Ultrafilters.Universe.Collapse
