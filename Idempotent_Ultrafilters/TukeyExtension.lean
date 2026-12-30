module

public import Idempotent_Ultrafilters.RelTukeyLimit
public import Idempotent_Ultrafilters.GeneratedTransfer
public import Idempotent_Ultrafilters.CollapseLeastExtension
public import Idempotent_Ultrafilters.OrderContinuum

/-! # Internal Tukey types in a selective extension

We use a choice extension only to extract a countable generation tree.
The tree descends with the reals; the converse cofinal map is built in
the original model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M D : Set V} {K : V} {p q : Mixed.Family}

namespace Rel

/-- All free ultrafilters have the same Tukey type, with maps in the model. -/
def SingleTukeyType (M : Set V) : Prop :=
  ∀ u v, IsUF M u → Mixed.FreeOn (reals M) u → IsUF M v →
    Mixed.FreeOn (reals M) v → TukeyBelow M u v

theorem tukey_iff_of_cover (h : TransitiveZF M) (hm : M.Countable)
    (dc : DependentChoice M) (cov : Cover M)
    (hp : SelectiveOn M p) (wp : family p ∈ M) (hq : IsUF M q) :
    TukeyBelow M q p ↔ Generated M p q := by
  refine ⟨fun t => ?_,fun g => g.tukeyBelow h dc hp wp⟩
  by_cases f : Mixed.FreeOn (reals M) q
  · obtain ⟨W,_,hw,sub,eq,_,ac,_⟩ := ch_extension h hm dc cov
    have hpw := (selective_iff h hw eq _).mp hp
    have hqw := of_free (sub hq.internal) (eq ▸ f)
    exact (generated_iff_of_same_reals h hw sub eq (ac.dependentChoice hw) wp).mpr
      ((t.enlarge sub).generated hw ac hpw (sub wp) hqw)
  · obtain ⟨i,rfl⟩ := hq.of_not_free f
    exact .principal i

theorem singleType_iff_of_least (h : TransitiveZF M) (hm : M.Countable)
    (dc : DependentChoice M) (cov : Cover M)
    (hp : SelectiveOn M p) (wp : family p ∈ M)
    (least : ∀ u, IsUF M u → Mixed.FreeOn (reals M) u → TukeyBelow M p u) :
    SingleTukeyType M ↔ ∀ u, IsUF M u → Generated M p u := by
  constructor
  · intro one u hu
    by_cases f : Mixed.FreeOn (reals M) u
    · exact (tukey_iff_of_cover h hm dc cov hp wp hu).mp (one u p hu f (of_free wp hp.1) hp.1)
    obtain ⟨i,rfl⟩ := hu.of_not_free f
    exact .principal i
  · intro gen u v hu _ hv fv
    exact ((gen u hu).tukeyBelow h dc hp wp).trans (least v hv fv) h hv.subset

end Rel

namespace Collapse

open RelativeL Rel

/-- Both characterizations in the generic extension of the least real model. -/
theorem tukey_over_reals {G : Set (P K)} (e : InaccessibleCut M D K)
    (h : TransitiveZF M) (hm : M.Countable) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) :
    let N := overReals ((site h e.height).ext G)
    let n := least_reals (models e h hc hg).outer
    ∀ F : Set (Reservoir N), Generic F →
      let A := (reservoirSite n.zf).ext F
      let u := genericFamily F
      (∀ q, IsUF A q → (TukeyBelow A q u ↔ Generated A u q)) ∧
      (SingleTukeyType A ↔ ∀ q, IsUF A q → Generated A u q) := by
  intro N n F hf A u
  obtain ⟨count,adj,dc,cov,_⟩ := least_extension e h hm hc hg n hf
  refine ⟨fun _ hq => tukey_iff_of_cover adj.zf count dc cov adj.selective adj.added hq,
    singleType_iff_of_least adj.zf count dc cov adj.selective adj.added ?_⟩
  intro q hq fq
  exact least_tukey_over_reals e h hm hc hg F hf q hq.internal (adj.same.symm ▸ fq)

end Collapse

end Idempotent_Ultrafilters.Universe
