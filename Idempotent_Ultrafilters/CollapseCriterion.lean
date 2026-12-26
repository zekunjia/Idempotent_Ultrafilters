module

public import Idempotent_Ultrafilters.CollapseUniform

/-! # The remaining ideal obstruction in the collapse model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse

variable {D : Set V} {K a b d : V} {G : Set (P K)}

theorem criterion (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    let N := realInner W
    ∀ F : Set (Reservoir N), Generic F →
      (HasIdempotent ((reservoirSite (models e h hc hg).lower).ext F) ↔
        ∃ J, EndpointIdeal N J) := by
  intro W N F hf
  have mo := models e h hc hg
  have hw : W.Countable := ((site h e.height).names_countable hm).image _
  exact ramsey_criterion mo.lower (hw.mono (realInner.subset W)) mo.dependent
    (ramsey e h hm hc hg) (uniform e h hm hc hg) hf

theorem separation_of_no_ideal (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    let N := realInner W
    (¬ ∃ J, EndpointIdeal N J) →
      ∃ F : Set (Reservoir N), Generic F ∧
        let A := (reservoirSite (models e h hc hg).lower).ext F
        A.Countable ∧ Adjoins N A (genericFamily F) ∧
          ∃ B : Set V, B.Countable ∧ SeparationPair A B (genericFamily F) :=
  (models e h hc hg).separation (((site h e.height).names_countable hm).image _)
    (ramsey e h hm hc hg) (uniform e h hm hc hg)

end Collapse

end Idempotent_Ultrafilters.Universe
