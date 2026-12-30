module

public import Idempotent_Ultrafilters.MahloReflectionCuts
public import Idempotent_Ultrafilters.ClubBounds
public import Idempotent_Ultrafilters.NonMahlo

/-!
# Stationary regulars and stationary inaccessible cuts

The closure points of a function moving every index strictly upwards
into a prescribed club belong to that club. We choose the function to
bound power sets as well. The resulting closed unbounded refinement
turns any regular limit point into a regular strong limit.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower

open ForcingName

variable {M D : Set V} {K C F t : V}

theorem closure_refinement (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (club : Club K C) (mf : F ∈ M) (fn : Functional F)
    (rise : ∀ i ∈ K, applyGraph F i ∈ C ∧ i ∈ applyGraph F i) (ht : t ∈ K) :
    ∃ B ∈ M, Club K B ∧ B ⊆ C ∧ ∀ a ∈ B, t ∈ a ∧ NonzeroLimit a ∧ ClosedUnder F a := by
  obtain ⟨B,mb,b,c⟩ := closure_club e h hc mf fn
    (fun i hi => club.subset (rise i hi).1) ht
  refine ⟨B,mb,b,?_,c⟩
  intro a ha
  obtain ⟨_,lim,closed⟩ := c a ha
  apply club.closed _ (b.subset ha) lim
  intro i hi
  have p := rise i (e.ordinal.mem_trans hi (b.subset ha))
  exact ⟨_,p.1,closed i hi,p.2⟩

theorem power_club (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (mc : C ∈ M) (club : Club K C) :
    ∃ B ∈ M, Club K B ∧ B ⊆ C ∧ ∀ a ∈ B, ZFSet.omega ∈ a ∧ NonzeroLimit a ∧
      ∀ i ∈ a, BelowSize M a (internalPower M i) := by
  have s := e.strongLimit h hc
  obtain ⟨F,mf,fn,bound⟩ := power_bounds s h hc mc club
  obtain ⟨B,mb,b,sub,c⟩ := closure_refinement e h hc club mf fn
    (fun i hi => ⟨(bound i hi).1,(bound i hi).2.1⟩) s.infinite
  refine ⟨B,mb,b,sub,fun a ha => ?_⟩
  obtain ⟨inf,lim,closed⟩ := c a ha
  refine ⟨inf,lim,fun i hi => ?_⟩
  exact ⟨_,closed i hi,(bound i (e.ordinal.mem_trans hi (b.subset ha))).2.2⟩

theorem Mahlo.reflect_strong (m : Mahlo M K) (e : InaccessibleCut M D K)
    (h : TransitiveZF M) (hc : InternalChoice M) (mc : C ∈ M) (club : Club K C) :
    ∃ a ∈ C, StrongLimit M a := by
  obtain ⟨B,mb,b,sub,closed⟩ := power_club e h hc mc club
  obtain ⟨a,ha,lim,reg⟩ := m B mb b
  have ak := b.subset ha
  exact ⟨a,sub ha,strongLimit_of_closure (h.transitive e.height ak) (e.ordinal.mem ak)
    (closed a ha).1 lim reg (closed a ha).2.2⟩

theorem Mahlo.reflect_nested (m : Mahlo M K) (e : InaccessibleCut M D K)
    (h : TransitiveZF M) (hc : InternalChoice M) (mc : C ∈ M) (club : Club K C) :
    ∃ a ∈ C, ∃ D', InaccessibleCut M D' a ∧ InaccessibleCut D D' a := by
  obtain ⟨a,ha,s⟩ := m.reflect_strong e h hc mc club
  exact ⟨a,ha,e.subcut h hc (club.subset ha) s⟩

theorem Mahlo.reflect (m : Mahlo M K) (e : InaccessibleCut M D K)
    (h : TransitiveZF M) (hc : InternalChoice M) (mc : C ∈ M) (club : Club K C) :
    ∃ a ∈ C, ∃ D', InaccessibleCut M D' a := by
  obtain ⟨a,ha,D',d,_⟩ := m.reflect_nested e h hc mc club
  exact ⟨a,ha,D',d⟩

theorem mahlo_iff_stationary_cuts (e : InaccessibleCut M D K)
    (h : TransitiveZF M) (hc : InternalChoice M) :
    Mahlo M K ↔ ∀ C ∈ M, Club K C → ∃ a ∈ C, ∃ D', InaccessibleCut M D' a := by
  refine ⟨fun m _ mc club => m.reflect e h hc mc club,?_⟩
  intro station C mc club
  obtain ⟨a,ha,_,d⟩ := station C mc club
  have s := d.strongLimit h hc
  exact ⟨a,ha,s.nonzeroLimit h,s.not_short⟩

end Idempotent_Ultrafilters.Universe.Tower
