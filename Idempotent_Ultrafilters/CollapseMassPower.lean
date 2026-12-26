module

public import Idempotent_Ultrafilters.CollapseIntermediate
public import Idempotent_Ultrafilters.CoreEnumerate
public import Idempotent_Ultrafilters.InnerSmallBase
public import Idempotent_Ultrafilters.UniverseSetTerms

/-! # Internal power sets of ground alphabets in intermediate models -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M D N : Set V} {K : V} {G : Set (P K)}

/-- Every intermediate subset of the alphabet belongs to the internal
power set at a single bounded stage. The name of that power set is
small, so the full collapse enumerates all the intermediate subsets. -/
theorem small_power (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (m : Intermediate e h G N) {A : V} (ma : A ∈ D) :
    SmallSet ((site h e.height).ext G) (internalPower N A) := by
  obtain ⟨a,ha,incl⟩ := m.below
  let T := site h (h.transitive e.height ha)
  have tg := trace_generic h e.height (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) hg
  have ground := T.core_ground e h (e.carrier h ha) tg ma
  have mp := internalPower_mem (T.generic_extension h tg) (incl (m.base (e.part ma)))
  have power := T.core_power e h (e.carrier h ha) tg ground mp (fun _ => mem_internalPower)
  have small := T.small_core_value e h tg ((site h e.height).generic_extension h hg)
    (trace_subset h e.height (h.transitive e.height ha) hg)
    (fun _ hx => core_small e h hc hg hx) power
  apply small.subset
  intro x hx
  obtain ⟨mx,sx⟩ := mem_internalPower.mp hx
  exact mem_internalPower.mpr ⟨incl mx,sx⟩

end Idempotent_Ultrafilters.Universe.Collapse
