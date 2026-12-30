module

public import Idempotent_Ultrafilters.CollapseReading
public import Idempotent_Ultrafilters.StageBook
public import Idempotent_Ultrafilters.CutBooks

/-!
# Small reading tables at inaccessible stages

A table supported on a stage reads the same real against the restricted
and full sets of labels. Each real of an inaccessible stage has such a
table in the underlying cut: choose a strictly earlier stage capturing
the real and bound the entire reading relation there.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M D : Set V} {K a t x : V} {G : Set (P K)}

theorem table_reads_trace (h : TransitiveZF M) (hk : K ∈ M) (ha : a ∈ M)
    (G : Set (P K))
    (ht : ∀ z ∈ t, ∃ p ∈ (site h ha).carrier, ∃ n ∈ ZFSet.omega, ZFSet.pair p n = z) :
    TableReads ((site h hk).labels G) t x ↔
      TableReads ((site h ha).labels (trace a G)) t x := by
  rw [trace_labels h hk ha G]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  apply iff_congr Iff.rfl
  constructor
  · rintro ⟨p,hp,edge⟩
    obtain ⟨q,hq,j,_,eq⟩ := ht _ edge
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact ⟨_,ZFSet.mem_inter.mpr ⟨hq,hp⟩,edge⟩
  · rintro ⟨p,hp,edge⟩
    exact ⟨_,(ZFSet.mem_inter.mp hp).2,edge⟩

theorem core_real_table (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {X : Set ℕ} (hx : X ∈ reals ((site h e.height).ext G)) :
    ∃ t ∈ D, TableReads ((site h e.height).labels G) t (real X) ∧
      ∀ z ∈ t, ∃ p ∈ (site h e.height).carrier, ∃ n ∈ ZFSet.omega, ZFSet.pair p n = z := by
  obtain ⟨a,ha,xa⟩ := real_stage e h hc hg hx
  have ma := h.transitive e.height ha
  have sub := e.ordinal.subset_of_mem ha
  have ag := trace_generic h e.height ma sub hg
  obtain ⟨t,mt,bound,read⟩ := (site h ma).ground_table h ag xa
  obtain ⟨B,mb,eb⟩ := e.cross h (e.carrier h ha) e.core.infinity
  have small := e.subsets h mb mt (fun z hz => (eb z).mpr (bound z hz))
  refine ⟨t,small,(table_reads_trace h e.height ma G bound).mpr read,?_⟩
  intro z hz
  obtain ⟨p,hp,w⟩ := bound z hz
  obtain ⟨q,rfl⟩ := ((site h ma).elements _).mp hp
  exact ⟨_,((carrier h e.height).choose_spec.2 _).mpr
    ⟨Condition.includeRows sub (decode a q),rfl⟩,w⟩

end Idempotent_Ultrafilters.Universe.Collapse
