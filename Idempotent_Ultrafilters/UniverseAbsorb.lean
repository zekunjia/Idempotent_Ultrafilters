module

public import Idempotent_Ultrafilters.UniverseStable

/-! # Forcing decisions by adjoining translates of members of an ultrafilter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {F U : Mixed.Family}

theorem meet_trace (h : TransitiveZF M) (hf : FreeBase (reals M) F)
    (hm : family U ∈ M) (hu : Mixed.FreeOn (reals M) U) (he : F ⊆ U)
    (hg : product (reals M) F U ⊆ F) :
    ∀ B ∈ F, ∀ A ∈ U, ¬ B ∩ traceOf U A ⊆ ∅ := by
  intro B hb A ha hd
  have hc := compl_mem_reals h (hu.subset ha)
  have ht : traceOf U Aᶜ ∈ F := by
    apply hf.upward hb (trace_mem h hm hc)
    intro n hn
    exact (hu.either _ (shift_mem h (hu.subset ha) n)).resolve_left
      fun e => hd ⟨hn,e⟩
  exact (hu.compl_iff (hu.subset ha)).mpr ha (he (hg ⟨hc,ht⟩))

theorem join_stable (h : TransitiveZF M) (hs : Stable F)
    (hm : family (joinBase (reals M) F U (traceOf U)) ∈ M) :
    Stable (joinBase (reals M) F U (traceOf U)) := by
  rintro X ⟨hx,B,hb,A,ha,hsu⟩
  refine ⟨trace_mem h hm hx,_,hs B hb,A,ha,?_⟩
  intro n hn
  refine ⟨shift_mem h hx n,shift B n,hn.1,shift A n,hn.2,?_⟩
  rw [← shift_trace]
  exact fun _ he => hsu he

theorem maximal_eq (h : TransitiveZF M) (hfm : family F ∈ M)
    (hf : FreeBase (reals M) F) (hs : Stable F) (hx : MaximalStable M F)
    (hm : family U ∈ M) (hu : FreeBase (reals M) U) (he : F ⊆ U)
    (hd : Mixed.FreeOn (reals M) U) : F = U := by
  have hg := absorbs h hfm hf hs hx hm hu he
  have hj := join_mem h hfm hm (traceOf U) (fun ha => traced h ha hm)
  have hb := join_base h hf hu (fun A ha B hb =>
    (trace_inter h hu (hu.subset ha) (hu.subset hb)).subset) (meet_trace h hf hm hd he hg)
  have hjf := hx _ hj hb (join_stable h hs hj) (into_join hf hu _)
  refine Set.Subset.antisymm he (fun A ha => hg ⟨hu.subset ha,hjf ?_⟩)
  exact ⟨trace_mem h hm (hu.subset ha),_,hf.univ,A,ha,Set.inter_subset_right⟩

end Idempotent_Ultrafilters.Universe
