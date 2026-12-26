module

public import Idempotent_Ultrafilters.InnerSmall
public import Idempotent_Ultrafilters.CoreEnumerate
public import Idempotent_Ultrafilters.CollapseStages
public import Idempotent_Ultrafilters.LeastRealModel

/-!
# Small boards over a bounded collapse stage

The condition alphabet descends as a subset of the finite collapse
on a countable ordinal. The earlier stage's own power set of that
alphabet has a name in the inaccessible core, and hence is enumerable
in the full extension. This suffices to descend any earlier family of
requirements, together with each table on conditions and numbers.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M N D : Set V} {K a b : V} {G : Set (P K)}

theorem board_small (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G)
    (n : RealModel ((site h e.height).ext G) N) (ha : a ∈ K) (hb : b ∈ K) {A B : V}
    (hs : A ⊆ (site h (h.transitive e.height hb)).carrier)
    (hA : A ∈ (site h (h.transitive e.height ha)).ext (trace a G))
    (hB : B ∈ (site h (h.transitive e.height ha)).ext (trace a G))
    (hsub : ∀ d ∈ B, d ⊆ A) :
    A ∈ N ∧ SmallSet N A ∧ B ∈ N ∧ SmallSet N B ∧
      (∀ U ∈ (site h (h.transitive e.height ha)).ext (trace a G),
        (∀ z ∈ U, ∃ r ∈ A, ∃ i ∈ ZFSet.omega, ZFSet.pair r i = z) → U ∈ N) := by
  let S := site h (h.transitive e.height ha)
  let T := site h (h.transitive e.height hb)
  have hw := (site h e.height).generic_extension h hg
  have hn := n.zf
  have tg := trace_generic h e.height (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) hg
  have sub := trace_subset h e.height (h.transitive e.height ha) hg
  have ht := S.generic_extension h tg
  have bw := (site h e.height).includes h hg.1 (h.transitive e.height hb)
  have bo := e.ordinal.mem hb
  have bn := (n.ord b bo).mpr bw
  have eq : T.carrier = (site hn bn).carrier := by
    ext z
    rw [T.elements,(site hn bn).elements]
    rfl
  have cn : T.carrier ∈ N := eq.symm ▸ (site hn bn).inside
  have cs : SmallSet N T.carrier := by
    rw [eq]
    exact small_carrier hn bn bo
      ((small_ordinal_iff hn hw n.sub n.same bn bo).mpr (collapses h e.height hg hb))
  have an := subset_down hw hn n.sub n.same cn cs (sub hA) hs
  have asmall := cs.subset hs
  have ca := S.core_subset e h (e.carrier h ha) tg
    (S.core_ground e h (e.carrier h ha) tg (e.carrier h hb)) hA hs
  obtain ⟨L,hL,el⟩ := ht.power _ hA
  have cl := S.core_power e h (e.carrier h ha) tg ca hL el
  have ls := S.small_core_value e h tg hw sub (fun _ hx => core_small e h hc hg hx) cl
  have bl : B ⊆ L := fun d hd => (el d).mpr ⟨ht.transitive hB hd,hsub d hd⟩
  obtain ⟨bn',bs⟩ := subsets_down hw hn n.sub n.same an asmall (sub hB) hsub (ls.subset bl)
  refine ⟨an,asmall,bn',bs,?_⟩
  intro U hu he
  obtain ⟨R,hr,er⟩ := cross_mem hn an hn.infinity
  have rs := asmall.cross hn (SmallSet.omega hn) hr (fun z hz => (er z).mp hz)
  exact subset_down hw hn n.sub n.same hr rs (sub hu) (fun z hz => (er z).mpr (he z hz))

end Idempotent_Ultrafilters.Universe.Collapse
