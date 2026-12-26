module

public import Idempotent_Ultrafilters.CollapsePairedSupply
public import Idempotent_Ultrafilters.StrongEquivalence

/-! # A pair of models separating free ultrafilters from additive idempotents -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M N : Set V}

variable {D : Set V} {K : V}

namespace Collapse

theorem no_endpoint_ideal (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) {G : Set (P K)}
    (hg : (site h e.height).GroundGeneric G) :
    ¬ ∃ J, EndpointIdeal (realInner ((site h e.height).ext G)) J :=
  no_ideal_of_paired_sites e h hm hc hg fun _ m nm cn _ _ mv fv =>
    paired_supply e h hc hg m nm cn mv fv.1

theorem no_idempotent (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) {G : Set (P K)}
    (hg : (site h e.height).GroundGeneric G) :
    ∀ F : Set (Reservoir (realInner ((site h e.height).ext G))), Generic F →
      ¬ HasIdempotent ((reservoirSite (models e h hc hg).lower).ext F) :=
  fun F hf hi => no_endpoint_ideal e h hm hc hg ((criterion e h hm hc hg F hf).mp hi)

end Collapse

theorem StrongLimit.separation_pair (e : StrongLimit M K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) :
    ∃ A B : Set V, A.Countable ∧ B.Countable ∧
      ∃ U, SeparationPair A B U ∧ HasWitness B := by
  obtain ⟨D,cut⟩ := e.cut h hc
  obtain ⟨G,hg,_⟩ := Collapse.build_models cut h hm hc
  obtain ⟨F,_,ca,_,B,cb,pair⟩ := Collapse.separation_of_no_ideal cut h hm hc hg
    (Collapse.no_endpoint_ideal cut h hm hc hg)
  exact ⟨_,B,ca,cb,_,pair,pair.witness⟩

end Idempotent_Ultrafilters.Universe
