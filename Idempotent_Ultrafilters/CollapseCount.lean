module

public import Idempotent_Ultrafilters.CollapseFactor
public import Idempotent_Ultrafilters.CutBooks
public import Idempotent_Ultrafilters.CutSmall
public import Idempotent_Ultrafilters.StageCount

/-! # Countability of the earlier real domains in the full extension -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse

variable {D : Set V} {K : V} {G : Set (P K)}

theorem stage_countable (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) {a : V} (ha : a ∈ K) :
    SmallSet ((site h e.height).ext G)
      (family (reals ((site h (h.transitive e.height ha)).ext (trace a G)))) := by
  let S := site h (h.transitive e.height ha)
  have tg := trace_generic h e.height (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) hg
  have sub := trace_subset h e.height (h.transitive e.height ha) hg
  have hw := (site h e.height).generic_extension h hg
  obtain ⟨B,hb,eb⟩ := e.cross h (e.carrier h ha) e.core.infinity
  obtain ⟨T,ht,et⟩ := e.power h hb
  apply TableReads.enumerate hw (sub (S.generic_mem h tg.1))
    (sub (reals_mem (S.generic_extension h tg))) (fun _ hx => (mem_internal_power.mp hx).2)
    (core_small e h hc hg ht)
  intro x hx
  obtain ⟨t,hm,hs,he⟩ := S.ground_table h tg (mem_internal_power.mp hx).1
  exact ⟨t,(et t).mpr ⟨hm,fun z hz => (eb z).mpr (hs z hz)⟩,he⟩

end Collapse

end Idempotent_Ultrafilters.Universe
