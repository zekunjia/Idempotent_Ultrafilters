module

public import Idempotent_Ultrafilters.CollapseReading
public import Idempotent_Ultrafilters.CollapseStable
public import Idempotent_Ultrafilters.HomogeneousTrace

/-! # Capturing all parameters in a single initial segment -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse
variable {D : Set V} {K a b : V} {G : Set (P K)}

theorem trace_trace (e : a ⊆ b) (G : Set (P K)) : trace a (trace b G) = trace a G := by
  ext p
  constructor
  · rintro ⟨q,⟨r,hr,er⟩,eq⟩
    exact ⟨r,hr,eq.trans er⟩
  · rintro ⟨q,hq,eq⟩
    let r := Condition.includeRows e (decode a p)
    have er : (decode b ((decode b).symm r)).val = (decode a p).val := by
      rw [Equiv.apply_symm_apply]
      rfl
    exact ⟨_,⟨_,hq,er.trans eq⟩,er.symm⟩

theorem stage_up (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hg : (site h e.height).GroundGeneric G) (ha : a ∈ K) (hb : b ∈ K) (hs : a ⊆ b) :
    (site h (h.transitive e.height ha)).ext (trace a G) ⊆
      (site h (h.transitive e.height hb)).ext (trace b G) := by
  have ht := trace_generic h e.height (h.transitive e.height hb) (e.ordinal.subset_of_mem hb) hg
  have he := trace_subset h _ (h.transitive e.height ha) ht
  rwa [trace_trace hs] at he

theorem parameter_stage (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) {x : V}
    (hx : x ∈ (site h e.height).ext G ∩ seedParams ((site h e.height).ext G)) :
    ∃ a : V, ∃ ha : a ∈ K, x ∈ (site h (h.transitive e.height ha)).ext (trace a G) := by
  let S := site h e.height
  let U := {y | ∃ a : V, ∃ ha : a ∈ K,
    y ∈ (site h (h.transitive e.height ha)).ext (trace a G)}
  apply seedParams.least (T := U) (S.generic_extension h hg) _ (fun _ ha => real_stage e h hc hg ha) _ hx
  · intro z hz ho
    have ha : (∅ : V) ∈ K := (e.ordinals _).mpr ⟨e.core.empty,ZFSet.isOrdinal_empty⟩
    have tg := trace_generic h e.height (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) hg
    exact ⟨_,ha,(site h (h.transitive e.height ha)).includes h tg.1 ((S.ordinals h hg.1 z ho).mp hz)⟩
  · rintro x ⟨a,ha,hx⟩ y ⟨b,hb,hy⟩
    obtain ⟨c,hc',ac,bc⟩ := common_bound e ha hb
    have hm := h.transitive e.height hc'
    have tg := trace_generic h e.height hm (e.ordinal.subset_of_mem hc') hg
    exact ⟨_,hc',ordered_mem ((site h hm).generic_extension h tg)
      (stage_up e h hg ha hc' ac hx) (stage_up e h hg hb hc' bc hy)⟩

end Collapse

end Idempotent_Ultrafilters.Universe
