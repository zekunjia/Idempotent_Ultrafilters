module

public import Idempotent_Ultrafilters.LawBoundedParameters

/-!
# Bounded parameters for intermediate choice models

An intermediate choice model lies below some initial collapse. Each
of its subsets of a ground ordinal generates a subextension whose
generic is a subset of the same fixed ground power set. A single
bounded code for all these subsets recovers the entire model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName RelativeL

variable {M D N : Set V} {K : V} {G : Set (P K)} {e : InaccessibleCut M D K}
  {h : TransitiveZF M}

/-- No particular name or forcing presentation of the intermediate
model is required. -/
theorem Intermediate.bounded_parameter (m : Intermediate e h G N)
    (hc : InternalChoice M) (hl : build M ∅ = M) (hg : (site h e.height).GroundGeneric G)
    (cn : InternalChoice N) :
    let W := (site h e.height).ext G
    ∃ a ∈ K, ∃ b ∈ W, b ⊆ a ∧ N = overSubset W a b := by
  intro W
  let S := site h e.height
  have hw : TransitiveZF W := S.generic_extension h hg
  have ord (i) (oi : i.IsOrdinal) : i ∈ W ↔ i ∈ N :=
    ⟨fun p => m.base ((S.ordinals h hg.1 i oi).mp p),fun p => m.sub hg p⟩
  obtain ⟨t,ht,nt⟩ := m.below
  let T := site h (h.transitive e.height ht)
  have gen := trace_generic h e.height (h.transitive e.height ht) (e.ordinal.subset_of_mem ht) hg
  obtain ⟨A,da,pow⟩ := e.power h (e.carrier h ht)
  obtain ⟨a,ha,b,mb,sb,code⟩ := e.power_code h hc m.zf m.base (m.strongLimit hc hg cn) da
  have na := m.base (h.transitive e.height ha)
  have oa := e.ordinal.mem ha
  have wb := m.sub hg mb
  refine ⟨a,ha,b,wb,sb,?_⟩
  let U := overSubset W a b
  obtain ⟨j,cu,_⟩ := bounded_intermediate e h hc hl hg ha wb sb
  have r : Reflecting N U := by
    unfold U
    rw [overSubset_absolute hw m.zf (m.sub hg na) oa na oa wb mb sb sb ord]
    exact reflecting m.zf (insert_mem m.zf mb na) (subset_seed_transitive oa sb)
  apply r.eq_of_subsets j.zf cu
  intro i ui oi X mx sx
  have mi := (S.ordinals h hg.1 i oi).mp (j.sub hg ui)
  obtain ⟨Q,pre,V',F,sub,hf,incl,minimal⟩ := T.generate_subset h gen mi (nt mx) sx
  have labels := minimal N m.zf m.base mx (V'.generic_mem h hf.1)
  have cover : V'.labels F ⊆ A := fun _ p =>
    (pow _).mpr (mem_internalPower.mp (sub (V'.labels_sub F p)))
  have lu := code U j.zf j.base (subset_parameter hw oa sb) _ labels cover
  exact V'.minimal h j.zf j.base lu incl

end Idempotent_Ultrafilters.Universe.Collapse
