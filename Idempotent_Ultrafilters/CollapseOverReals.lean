module

public import Idempotent_Ultrafilters.RelativeLReals
public import Idempotent_Ultrafilters.CollapseSequence

/-! # The two extensions of the constructible universe over the reals -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

variable {M N D : Set V} {K a b : V} {G : Set (P K)}

open RelativeL

/-- All three generic filters are arbitrary. The intermediate model
is constructed, not supplied as an additional hypothesis. -/
theorem over_reals (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    let N := overReals W
    let n := least_reals (models e h hc hg).outer
    LeastRealModel W N ∧ DependentChoice N ∧
    ∀ F : Set (Reservoir N), ∀ hf : Generic F,
      let A := (reservoirSite n.zf).ext F
      A.Countable ∧ Adjoins N A (genericFamily F) ∧ DependentChoice A ∧
      HasFree A ∧ ¬ HasIdempotent A ∧ ¬ OrdersReals A ∧
      ∀ H, (SequenceSite.realSite (first_zf n hf)).GroundGeneric H →
        let T := (SequenceSite.realSite (first_zf n hf)).ext H
        T.Countable ∧ SeparationPair A T (genericFamily F) ∧ HasWitness T ∧
        (∀ v, family v ∈ A → Mixed.FreeOn (reals A) v → OldWitness A T v) ∧
        ∀ q, family q ∈ T → Mixed.FreeOn (reals T) q → Mixed.IdempotentOn (reals T) q →
          NewIdempotent A T q := by
  intro W N n
  have mo := models e h hc hg
  refine ⟨n,n.dependent mo.outer (mo.choice.dependentChoice mo.outer),?_⟩
  intro F hf A
  obtain ⟨count,ad,dc,_,fr,ni,ord⟩ := least_extension e h hm hc hg n hf
  refine ⟨count,ad,dc,fr,ni,ord,fun H hh => ?_⟩
  obtain ⟨_,_,ct,p⟩ := least_two_step e h hm hc hg n hf hh
  exact ⟨ct,p,p.witness,fun _ => p.avoidance.old,fun _ => p.avoidance.new⟩

end Idempotent_Ultrafilters.Universe.Collapse
