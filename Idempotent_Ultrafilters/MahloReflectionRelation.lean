module

public import Idempotent_Ultrafilters.MahloReflectionLevels

/-!
# Reflecting prescribed witness requirements at a Mahlo height

A relation may use parameters from the entire ambient universe, not
just the large inaccessible cut. The smaller cut captures witnesses
from the larger one for every input in the smaller cut. No elementarity
of the two structures is assumed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower

open ForcingName

variable {M D : Set V} {K C t R : V}

/-- Stationarily many cuts capture the witnesses of one prescribed
ambient-definable relation. The lower bound on heights is arbitrary. -/
theorem Mahlo.reflect_definable (m : Mahlo M K) (e : InaccessibleCut M D K)
    (h : TransitiveZF M) (hc : InternalChoice M) (mc : C ∈ M) (club : Club K C)
    {P : V → V → Prop} (hp : Definable M (fun v : Env 2 => P (v 1) (v 0))) (ht : t ∈ K) :
    ∃ a ∈ C, t ∈ a ∧ ∃ D', InaccessibleCut M D' a ∧ InaccessibleCut D D' a ∧
      D' ⊆ D ∧ ∀ x ∈ D', (∃ y ∈ D, P x y) → ∃ y ∈ D', P x y := by
  obtain ⟨d,s,ed⟩ := e.stage h hc
  obtain ⟨u,tu,level⟩ := s.levels hc
  obtain ⟨F,mf,fn,bound⟩ := s.witness_bounds hc mc club tu level hp
  obtain ⟨B,mb,b,sub,c⟩ := closure_refinement e h hc club mf fn
    (fun i hi => ⟨(bound i hi).1,(bound i hi).2.1⟩) ht
  obtain ⟨a,ha,D',cut,nested⟩ := m.reflect_nested e h hc mb b
  obtain ⟨ta,_,closed⟩ := c a ha
  obtain ⟨d',s',ed'⟩ := cut.stage h hc
  have ak := e.ordinal.subset_of_mem (b.subset ha)
  have inside (x : V) : x ∈ D' ↔ ∃ i ∈ a, x ∈ u i :=
    (ed' x).trans (s'.mem_union_iff (fun i hi => level i (ak hi)) x)
  refine ⟨a,sub ha,ta,D',cut,nested,nested.part,?_⟩
  rintro x hx ⟨y,hy,p⟩
  obtain ⟨i,hi,xi⟩ := (inside x).mp hx
  obtain ⟨z,hz,q⟩ := (bound i (ak hi)).2.2 x xi ⟨y,(ed y).mp hy,p⟩
  exact ⟨z,(inside z).mpr ⟨_,closed i hi,hz⟩,q⟩

theorem Mahlo.reflect_relation (m : Mahlo M K) (e : InaccessibleCut M D K)
    (h : TransitiveZF M) (hc : InternalChoice M) (mc : C ∈ M) (club : Club K C)
    (mr : R ∈ M) (ht : t ∈ K) :
    ∃ a ∈ C, t ∈ a ∧ ∃ D', InaccessibleCut M D' a ∧ InaccessibleCut D D' a ∧
      D' ⊆ D ∧ ∀ x ∈ D', (∃ y ∈ D, ZFSet.pair x y ∈ R) → ∃ y ∈ D', ZFSet.pair x y ∈ R :=
  m.reflect_definable e h hc mc club (P := fun x y => ZFSet.pair x y ∈ R)
    ((Term.param mr).relation (first M 0).weaken (first M 1) h) ht

theorem Mahlo.reflect_function (m : Mahlo M K) (e : InaccessibleCut M D K)
    (h : TransitiveZF M) (hc : InternalChoice M) (mc : C ∈ M) (club : Club K C)
    (mr : R ∈ M) (fn : Functional R) (ht : t ∈ K) :
    ∃ a ∈ C, t ∈ a ∧ ∃ D', InaccessibleCut M D' a ∧ InaccessibleCut D D' a ∧
      D' ⊆ D ∧ ∀ x ∈ D', ∀ y ∈ D, ZFSet.pair x y ∈ R → y ∈ D' := by
  obtain ⟨a,ha,ta,D',cut,nested,sub,capture⟩ := m.reflect_relation e h hc mc club mr ht
  refine ⟨a,ha,ta,D',cut,nested,sub,fun x hx y hy p => ?_⟩
  obtain ⟨z,hz,q⟩ := capture x hx ⟨y,hy,p⟩
  exact fn q p ▸ hz

/-- When there is no extra club constraint. -/
theorem Mahlo.reflect_relation_above (m : Mahlo M K) (e : InaccessibleCut M D K)
    (h : TransitiveZF M) (hc : InternalChoice M) (mr : R ∈ M) (ht : t ∈ K) :
    ∃ a ∈ K, t ∈ a ∧ ∃ D', InaccessibleCut M D' a ∧ InaccessibleCut D D' a ∧
      D' ⊆ D ∧ ∀ x ∈ D', (∃ y ∈ D, ZFSet.pair x y ∈ R) → ∃ y ∈ D', ZFSet.pair x y ∈ R := by
  apply m.reflect_relation e h hc e.height _ mr ht
  exact ⟨fun _ p => p,fun _ p => (e.strongLimit h hc).larger h p,fun _ p _ _ => p⟩

end Idempotent_Ultrafilters.Universe.Tower
