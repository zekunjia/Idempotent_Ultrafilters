module

public import Idempotent_Ultrafilters.CollapseOverReals
public import Idempotent_Ultrafilters.CompareBranches

/-! # Exact reservoirs and exclusion over the least real model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

variable {M N D : Set V} {K : V} {G : Set (P K)}

theorem no_ideal_least (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (n : LeastRealModel ((site h e.height).ext G) N) :
    ¬ ∃ J, EndpointIdeal N J := by
  rintro ⟨J,d⟩
  have mo := models e h hc hg
  exact no_endpoint_ideal e h hm hc hg ⟨J,d.enlarge
    (n.least _ (RealModel.inner mo.outer)) (n.same.trans mo.reals_eq.symm)⟩

theorem no_ideal_over_reals (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    ¬ ∃ J, EndpointIdeal (RelativeL.overReals ((site h e.height).ext G)) J :=
  no_ideal_least e h hm hc hg (RelativeL.least_reals (models e h hc hg).outer)

/-- Keep an arbitrary real parameter in the stage and find a branch-reflecting
reservoir lying entirely in the prescribed infinite set. -/
theorem reflecting_reservoir (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    ∀ z ∈ reals W, ∀ C ∈ reals W, C.Infinite → ∃ a, ∃ ha : a ∈ K,
      let B := (site h (h.transitive e.height ha)).ext (trace a G)
      z ∈ reals B ∧ C ∈ reals B ∧ ∃ N : Set V, ∃ w : Mixed.Family, ∃ X ∈ reals W,
        Intermediate e h G N ∧ N ⊆ W ∧ InternalChoice N ∧ Adjoins B N w ∧ C ∈ w ∧
        X ⊆ C ∧ Pseudo w X ∧ BranchReflection N w X := by
  intro W z hz C hC hi
  obtain ⟨b,hb,zb⟩ := real_stage e h hc hg hz
  obtain ⟨c,hc',cc⟩ := real_stage e h hc hg hC
  obtain ⟨a,ha,ba,ca⟩ := common_bound e hb hc'
  have za := stage_up e h hg hb ha ba (show real z ∈ _ from zb)
  have ac := stage_up e h hg hc' ha ca (show real C ∈ _ from cc)
  obtain ⟨N,w,X,hX,m,sub,cn,ad,aw,hp,r⟩ := reflecting_intermediate e h hm hc hg ha C ac hi
  have inf : (X ∩ C).Infinite :=
    (hp.1.sdiff (hp.2 C aw)).mono fun x (hx : x ∈ X \ (X \ C)) =>
      ⟨hx.1,Classical.byContradiction fun hn => hx.2 ⟨hx.1,hn⟩⟩
  refine ⟨a,ha,za,ac,N,w,X ∩ C,inter_mem_reals (models e h hc hg).outer hX hC,
    m,sub,cn,ad,aw,inter_subset_right,⟨inf,?_⟩,?_⟩
  · exact fun A hA => (hp.2 A hA).subset fun _ hx => ⟨hx.1.1,hx.2⟩
  · exact fun _ hu _ hl _ hc'' _ hb' _ sy yi =>
      r _ hu _ hl _ hc'' _ hb' _ (sy.trans inter_subset_left) yi

end Idempotent_Ultrafilters.Universe.Collapse
