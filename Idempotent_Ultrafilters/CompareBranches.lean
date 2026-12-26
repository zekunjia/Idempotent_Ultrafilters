module

public import Idempotent_Ultrafilters.PureReflect
public import Idempotent_Ultrafilters.CompareRecode
public import Idempotent_Ultrafilters.ComparePseudo

/-! # A reflecting reservoir between a bounded stage and the collapse -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

def BranchReflection (N : Set V) (w : Mixed.Family) (X : Set ℕ) :=
  ∀ W ∈ N, ∀ L ∈ N, ∀ C ∈ N, ∀ bits ∈ N, ∀ Y : Set ℕ, Y ⊆ X → Y.Infinite →
    (∃ f, Traces W L C bits Y f) →
      ∃ A ∈ w, ∃ g, omegaGraph g ∈ N ∧ Traces W L C bits A g

namespace Collapse

theorem reflecting_intermediate {D : Set V} {K a : V} {G : Set (P K)}
    (e : InaccessibleCut M D K) (h : TransitiveZF M) (hm : M.Countable)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) (ha : a ∈ K) :
    let B := (site h (h.transitive e.height ha)).ext (trace a G)
    let W := (site h e.height).ext G
    ∀ A ∈ reals B, A.Infinite → ∃ N : Set V, ∃ w : Mixed.Family, ∃ X ∈ reals W,
      Intermediate e h G N ∧ N ⊆ W ∧ InternalChoice N ∧ Adjoins B N w ∧ A ∈ w ∧ Pseudo w X ∧
        BranchReflection N w X := by
  intro B W A hA hi
  obtain ⟨F,hf,sub,aw,ad⟩ := selective_stage e h hm hc hg ha A hA hi
  have hb := stage_zf e h hg ha
  have tg := trace_generic h e.height (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) hg
  have cb := (site h (h.transitive e.height ha)).full_choice h tg.1 hb hc
  have cn := (reservoirSite hb).full_choice hb hf.1 ad.zf cb
  have hs := stage_countable e h hc hg ha
  rw [ad.same] at hs
  obtain ⟨X,hX,hp⟩ := pseudo_of_small ad.zf ((site h e.height).generic_extension h hg)
    (sub ad.added) ad.selective.1 hs
  have m := stage_reservoir e h hc hg ha hf (sub ((reservoirSite hb).generic_mem hb hf.1))
  refine ⟨_,_,X,hX,m,sub,cn,ad,aw,hp,?_⟩
  exact fun _ hu _ hl _ hc' _ hb' _ sy yi =>
    Pure.reflect_below ad.zf cn ad.added ad.selective hu hl hc' hb' hp sy yi

theorem reflecting_stage {D : Set V} {K a : V} {G : Set (P K)}
    (e : InaccessibleCut M D K) (h : TransitiveZF M) (hm : M.Countable)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) (ha : a ∈ K) :
    let B := (site h (h.transitive e.height ha)).ext (trace a G)
    let W := (site h e.height).ext G
    ∀ A ∈ reals B, A.Infinite → ∃ N : Set V, ∃ w : Mixed.Family, ∃ X ∈ reals W,
      N ⊆ W ∧ InternalChoice N ∧ Adjoins B N w ∧ A ∈ w ∧ Pseudo w X ∧
        BranchReflection N w X := by
  intro B W A hA hi
  obtain ⟨N,w,X,hX,_,r⟩ := reflecting_intermediate e h hm hc hg ha A hA hi
  exact ⟨N,w,X,hX,r⟩

end Collapse

end Idempotent_Ultrafilters.Universe
