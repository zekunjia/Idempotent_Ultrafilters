module

public import Idempotent_Ultrafilters.SampleNames
public import Idempotent_Ultrafilters.RawValuation

/-!
# A complete system labelled by all ground tables

A label is a ground set of condition–number pairs. Its row is the real
obtained by evaluating that very table; the affirmative events can be
chosen independently.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.SampleNames

open ForcingName

variable {B : Set V} {I : Type} [Preorder I] (S : Site B I)

noncomputable def tables (h : TransitiveZF B) : V :=
  (h.power _ (S.table_mem h h.infinity)).choose

theorem tables_mem (h : TransitiveZF B) : tables S h ∈ B :=
  (h.power _ (S.table_mem h h.infinity)).choose_spec.1

theorem mem_tables (h : TransitiveZF B) (T : V) :
    T ∈ tables S h ↔ T ∈ B ∧ ∀ x ∈ T, ∃ p ∈ S.carrier, ∃ i ∈ ZFSet.omega, ZFSet.pair p i = x := by
  rw [tables,(h.power _ (S.table_mem h h.infinity)).choose_spec.2 T]
  apply and_congr_right
  intro _
  change (∀ ⦃x⦄, x ∈ T → x ∈ ZFSet.prod S.carrier ZFSet.omega) ↔ _
  simp only [ZFSet.mem_prod,eq_comm]

theorem all_rows (h : TransitiveZF B) :
    ∃ R ∈ B, ∀ T ∈ tables S h, ∀ p : I, ∀ n : ℕ,
      ZFSet.pair (S.code p) (ZFSet.pair T (nat n)) ∈ R ↔ ZFSet.pair (S.code p) (nat n) ∈ T := by
  obtain ⟨A,ha,ea⟩ := cross_mem h (tables_mem S h) h.infinity
  let P (p z : V) := ∃ T ∈ tables S h, ∃ i ∈ ZFSet.omega,
    ZFSet.pair T i = z ∧ ZFSet.pair p i ∈ T
  have d : Definable B fun v : Env 2 => P (v 0) (v 1) := by
    unfold P
    apply Tower.bex h (Term.param (tables_mem S h))
    apply Tower.bex h (Term.param h.infinity)
    have t := (first B 2).weaken
    have i := first B 3
    exact ((t.pair i h).eq (Term.var B (3 : Fin 4))).and
      (t.relation (first B 1).weaken.weaken i h)
  obtain ⟨R,hr,er⟩ := relation_set h S.inside ha (R := P) d
  refine ⟨R,hr,fun T ht p n => ?_⟩
  rw [er]
  constructor
  · rintro ⟨a,_,z,_,⟨t,_,i,_,rfl,e⟩,eq⟩
    obtain ⟨rfl,et⟩ := ZFSet.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp et
    exact e
  · intro e
    exact ⟨_,S.point p,_,(ea _).mpr ⟨T,ht,_,nat_mem_omega n,rfl⟩,
      ⟨T,ht,_,nat_mem_omega n,rfl,e⟩,rfl⟩

noncomputable def allNames (h : TransitiveZF B) {Y : V} (hy : Y ∈ B) : SampleNames S where
  labels := tables S h
  yes := Y
  rows := (all_rows S h).choose
  labels_mem := tables_mem S h
  yes_mem := hy
  rows_mem := (all_rows S h).choose_spec.1

theorem allNames_row (h : TransitiveZF B) {Y : V} (hy : Y ∈ B)
    {T : V} (ht : T ∈ tables S h) (G : Set I) (n : ℕ) :
    n ∈ (allNames S h hy).row G T ↔ Hit S G T (nat n) :=
  exists_congr fun p => and_congr_right fun _ => (all_rows S h).choose_spec.2 T ht p n

theorem allNames_complete (h : TransitiveZF B) {Y : V} (hy : Y ∈ B) :
    (allNames S h hy).Complete := by
  intro T ht sub
  have hm := (mem_tables S h T).mpr ⟨ht,sub⟩
  exact ⟨T,hm,fun G _ => allNames_row S h hy hm G⟩

theorem allNames_value (h : TransitiveZF B) {Y : V} (hy : Y ∈ B)
    {T : V} (ht : T ∈ tables S h) {G : Set I} {X : Set ℕ}
    (read : TableReads (S.labels G) T (real X)) : (allNames S h hy).row G T = X := by
  ext n
  rw [allNames_row S h hy ht,hit_iff,← read _ (nat_mem_omega n),mem_real]

end Idempotent_Ultrafilters.Universe.SampleNames
