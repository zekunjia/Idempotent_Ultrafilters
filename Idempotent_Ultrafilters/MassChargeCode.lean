module

public import Idempotent_Ultrafilters.MassReader
public import Idempotent_Ultrafilters.MassChargeOps

/-! # The ground set of codes for finitely additive probability charges

A table need only store readings for internal subsets of the space X.
Intersecting arguments with X extends the reading to all sets and makes
the support condition automatic, even for a malformed table.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M : Set V} {k : ℕ} {X L : V} {w : V → ℝ}

theorem Cut.le {f g : Env k → ℝ} (cf : Cut M f) (cg : Cut M g) (h : TransitiveZF M) :
    Definable M (fun v => f v ≤ g v) :=
  (cg.lt cf h).neg.congr fun _ _ => not_lt

theorem Cut.eq {f g : Env k → ℝ} (cf : Cut M f) (cg : Cut M g) (h : TransitiveZF M) :
    Definable M (fun v => f v = g v) :=
  ((cf.le cg h).and (cg.le cf h)).congr fun _ _ => le_antisymm_iff.symm

noncomputable def tableWeight (X c A : V) : ℝ := readWeight c (A ∩ X)

theorem tableWeight_cut (h : TransitiveZF M) {x c a : Env k → V}
    (hx : Term M x) (hc : Term M c) (ha : Term M a) :
    Cut M (fun v => tableWeight (x v) (c v) (a v)) :=
  readWeight_cut h hc (ha.intersection hx h)

theorem tableWeight_internal (h : TransitiveZF M) (mx : X ∈ M) (mc : L ∈ M) :
    Internal M (tableWeight X L) :=
  fun ha => tableWeight_cut h (Term.param mx) (Term.param mc) ha

theorem tableWeight_family (h : TransitiveZF M) (mx : X ∈ M) :
    Family M (tableWeight X) :=
  fun hc ha => tableWeight_cut h (Term.param mx) hc ha

theorem charge_def (h : TransitiveZF M) {x c : Env k → V}
    (hx : Term M x) (hc : Term M c) :
    Definable M (fun v => Charge M (x v) (tableWeight (x v) (c v))) := by
  have total := (tableWeight_cut h hx hc hx).eq (Cut.one h) h
  have add : Definable M fun v => ∀ A ∈ M, ∀ B ∈ M, (∀ z ∈ A, z ∉ B) →
      tableWeight (x v) (c v) (A ∪ B) =
        tableWeight (x v) (c v) A + tableWeight (x v) (c v) B := by
    have a := (first M k).weaken
    have b := first M (k+1)
    have dis := Tower.ball h a (fun v z => z ∉ v 0) ((first M (k+2)).mem b.weaken).neg
    have test {a : Env (k+2) → V} (ha : Term M a) :=
      tableWeight_cut h hx.weaken.weaken hc.weaken.weaken ha
    have e := (test (a.join b h)).eq ((test a).add (test b) h) h
    exact (dis.imp e).all.all.congr fun _ _ => by simp only [Fin.cons_zero,drop_cons]
  apply (total.and add).congr
  intro v hv
  refine ⟨fun e => ⟨tableWeight_internal h (hx.closed v hv) (hc.closed v hv),
    fun _ _ => readWeight_bounds _ _,e.1,?_,e.2⟩,fun hw => ⟨hw.total,hw.add⟩⟩
  intro A _
  have eq : (A ∩ x v) ∩ x v = A ∩ x v := ZFSet.inter_eq_left_of_subset
    fun _ hz => (ZFSet.mem_inter.mp hz).2
  unfold tableWeight
  rw [eq]

/-- Domain for the individual entries of a table. -/
noncomputable def entries (M : Set V) (X : V) : V :=
  ZFSet.prod (internalPower M X) (ZFSet.prod ZFSet.omega ZFSet.omega)

theorem entries_mem (h : TransitiveZF M) (mx : X ∈ M) : entries M X ∈ M := by
  have natTerm : Term M (fun _ : Env 0 => ZFSet.omega) := Term.param h.infinity
  exact ((Term.param (internalPower_mem h mx)).product (natTerm.product natTerm h) h).closed
    Fin.elim0 (fun i => Fin.elim0 i)

noncomputable def tables (M : Set V) (X : V) : V :=
  ZFSet.sep (fun c => Charge M X (tableWeight X c)) (internalPower M (entries M X))

theorem mem_tables : L ∈ tables M X ↔
    L ∈ M ∧ L ⊆ entries M X ∧ Charge M X (tableWeight X L) := by
  rw [tables,ZFSet.mem_sep,mem_internalPower,and_assoc]

theorem tables_mem (h : TransitiveZF M) (mx : X ∈ M) : tables M X ∈ M := by
  obtain ⟨D,hd,ed⟩ :=
    (charge_def h (Term.param mx) (first M 0)).separate h (internalPower_mem h (entries_mem h mx))
  have e : tables M X = D := ZFSet.ext fun z => by rw [tables,ZFSet.mem_sep,ed]
  rwa [e]

/-- A charge is determined on all ground arguments by its table on subsets
of X. Restricting the code to the entry domain deletes any irrelevant pairs. -/
theorem Charge.table (hw : Charge M X w) (h : TransitiveZF M) (mx : X ∈ M) :
    ∃ c ∈ tables M X, ∀ A ∈ M, tableWeight X c A = w A := by
  obtain ⟨L,ml,el⟩ := Internal.code (w := w) hw.coded h (internalPower_mem h mx)
  let c := L ∩ entries M X
  have mc : c ∈ M := internal_inter h ml (entries_mem h mx)
  have eq (A : V) (ma : A ∈ M) : tableWeight X c A = w A := by
    have ha := internal_inter h ma mx
    have sub : A ∩ X ∈ internalPower M X :=
      mem_internalPower.mpr ⟨ha,fun _ e => (ZFSet.mem_inter.mp e).2⟩
    rw [hw.support A ma]
    apply readWeight_eq (hw.bounded _ ha)
    intro i j
    have pair : ZFSet.pair (A ∩ X) (ZFSet.pair (nat i) (nat j)) ∈ entries M X :=
      ZFSet.pair_mem_prod.mpr ⟨sub,ZFSet.pair_mem_prod.mpr ⟨nat_mem_omega i,nat_mem_omega j⟩⟩
    exact ZFSet.mem_inter.trans ((and_iff_left pair).trans (el _ sub i j))
  refine ⟨c,mem_tables.mpr ⟨mc,fun _ e => (ZFSet.mem_inter.mp e).2,?_⟩,eq⟩
  refine ⟨tableWeight_internal h mx mc,fun _ _ => readWeight_bounds _ _,
    (eq X mx).trans hw.total,?_,?_⟩
  · intro A ma
    rw [eq _ ma,eq _ (internal_inter h ma mx),hw.support A ma]
  · intro A ma B mb dis
    rw [eq _ (Reflection.union_mem h ma mb),eq _ ma,eq _ mb,hw.add _ ma _ mb dis]

end Idempotent_Ultrafilters.Universe.Mass
