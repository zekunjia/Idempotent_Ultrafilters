module

public import Idempotent_Ultrafilters.MathiasSite
public import Idempotent_Ultrafilters.CutCarriers
public import Idempotent_Ultrafilters.CoreEnumerate
public import Idempotent_Ultrafilters.CollapseFactor

/-! # Mathias generics inside the collapse -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse

variable {D : Set V} {K a : V} {G : Set (P K)}

theorem stage_zf (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hg : (site h e.height).GroundGeneric G) (ha : a ∈ K) :
    TransitiveZF ((site h (h.transitive e.height ha)).ext (trace a G)) :=
  (site h (h.transitive e.height ha)).generic_extension h
    (trace_generic h e.height _ (e.ordinal.subset_of_mem ha) hg)

theorem mathias_over_stage (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) (ha : a ∈ K)
    (p : Mathias.Condition ((site h (h.transitive e.height ha)).ext (trace a G))) :
    let T := Mathias.site (stage_zf e h hg ha)
    ∃ H, T.GroundGeneric H ∧ p ∈ H ∧ T.labels H ∈ (site h e.height).ext G ∧
      T.ext H ⊆ (site h e.height).ext G := by
  let S := site h (h.transitive e.height ha)
  have tg := trace_generic h e.height (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) hg
  have sub := trace_subset h e.height (h.transitive e.height ha) hg
  have hw := (site h e.height).generic_extension h hg
  have hd := ((site h e.height).full_choice h hg.1 hw hc).dependentChoice hw
  let T := Mathias.site (stage_zf e h hg ha)
  apply S.generic_over_stage e h (e.carrier h ha) tg hw sub
    (fun _ hx => core_small e h hc hg hx) hd T _ p
  apply S.core_pair_family e h (e.carrier h ha) tg T.inside
  intro z hz
  obtain ⟨q,rfl⟩ := (T.elements _).mp hz
  exact ⟨q.s,q.A,rfl⟩

theorem mathias_real (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) (ha : a ∈ K)
    {X : Set ℕ} (hx : X ∈ reals ((site h (h.transitive e.height ha)).ext (trace a G)))
    (hi : X.Infinite) :
    ∃ H, (Mathias.site (stage_zf e h hg ha)).GroundGeneric H ∧
      Mathias.path H ∈ reals ((site h e.height).ext G) ∧
      (Mathias.path H).Infinite ∧ Mathias.path H ⊆ X := by
  let p : Mathias.Condition ((site h (h.transitive e.height ha)).ext (trace a G)) :=
    ⟨∅,Set.finite_empty,X,hx,hi,fun _ h => h.elim⟩
  obtain ⟨H,hH,hp,_,hs⟩ := mathias_over_stage e h hc hg ha p
  obtain ⟨hr,hin,hb⟩ := Mathias.generic_real _ hH
  refine ⟨H,hH,hs hr,hin,fun _ hj => ?_⟩
  exact ((hb p hp).2 hj).resolve_left (fun h => h.elim)

end Collapse

end Idempotent_Ultrafilters.Universe
