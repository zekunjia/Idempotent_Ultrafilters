module

public import Idempotent_Ultrafilters.TowerHistory
public import Idempotent_Ultrafilters.TowerBook
public import Idempotent_Ultrafilters.TowerLadder
public import Idempotent_Ultrafilters.TowerFilter
public import Idempotent_Ultrafilters.FamilyChoice
public import Idempotent_Ultrafilters.CollapseContinuum

/-! # Coding a well-order into a selective ultrafilter off the Mahlo case -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower

open ForcingName Set

noncomputable section


open RelativeL

variable {M : Set V} {K : V}

/-- The stationary-regulars formulation, used at an inaccessible cardinal.
Only nonzero limit ordinals are tested. A map with cofinal range on a
subset of a smaller ordinal suffices to witness nonregularity. -/
def Mahlo (M : Set V) (K : V) : Prop :=
  ∀ C ∈ M, Club K C → ∃ c ∈ C, NonzeroLimit c ∧ ¬ Short M c

/-- The club need not be constructible, just the short cofinal maps at its
limit points. Every real-preserving inner model containing the resulting
ultrafilter recovers a well-order. -/
theorem coding (h : TransitiveZF M) (dc : DependentChoice M) (k : FirstUncountable M K)
    (ch : ContinuumHypothesis M) {C : V} (mc : C ∈ M) (club : Club K C)
    (short : ∀ c ∈ C, NonzeroLimit c → Short (build M ∅) c) :
    ∃ p, family p ∈ M ∧ SelectiveOn M p ∧
      ∀ N, RealModel M N → family p ∈ N → OrdersReals N := by
  have ok := k.2.1
  obtain ⟨E,le,fn,map,shape⟩ := ladders h k.1 ok
  have pr : Proper E := by
    refine ⟨fn,fun w hw => ?_⟩
    obtain ⟨c,hc,d,_,l,eq⟩ := shape w hw
    exact ⟨c,ok.mem hc,d,l,eq⟩
  obtain ⟨f,mf,e⟩ := club.enumerate h dc k mc
  obtain ⟨r,z,g,book,valid,onto⟩ := book_exists h k ch mf
    (fun i hi => club.subset (e.mem i hi))
  obtain ⟨Y,mg,eq⟩ := write h k.1 ok (build_sub h h.empty le) book valid
  have down := descending ok club e pr
    (fun c hc lim => map c (club.subset hc) (short c hc lim)) valid eq

  obtain ⟨p,mp,sp,hit⟩ := filter_exists (A := Y) (r := r) h ok mg
    (fun _ _ => pool_state ..) (fun i hi => (down i hi).1) (fun i hi => (down i hi).2)
    (fun i hi => by rw [eq i hi]; exact thin_decides _ _)
    (fun i hi a ha => by rw [eq i hi,ha]; exact thin_select _ _) onto
  refine ⟨p,mp,sp,fun N n mn => ?_⟩
  have t := read h n k.1 ok (ladder_mem n le) valid mg eq mn sp.1 hit
  exact orders_reals (r := r) n.zf ok t (fun _ _ => listed_state ..) (by rwa [n.same])

theorem selective_of_not_mahlo (h : TransitiveZF M) (dc : DependentChoice M)
    (k : FirstUncountable M K) (ch : ContinuumHypothesis M)
    (bad : ¬ Mahlo (build M ∅) K) :
    ∃ p, family p ∈ M ∧ SelectiveOn M p ∧
      ∀ N, RealModel M N → family p ∈ N → OrdersReals N := by
  unfold Mahlo at bad
  push Not at bad
  obtain ⟨C,mc,club,short⟩ := bad
  exact coding h dc k ch (build_sub h h.empty mc) club short

end

end Idempotent_Ultrafilters.Universe.Tower
