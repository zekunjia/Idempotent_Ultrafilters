module

public import Idempotent_Ultrafilters.LawReindexGates

/-! # A ground ledger for variable gate addresses

An outer enumeration may choose a different answer instruction in
each program. The table used to read its label is independent of
both the enumeration and the chosen instruction addresses.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Program

open ForcingName Set

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}
  (d : System N W v R)

noncomputable def gateLedger := ZFSet.sep (fun z => ∃ x ∈ N,
  Solves d (leftPart (leftPart z)) x ∧
    rightPart z = d.name (inputs (leftPart (leftPart z)) (num (rightPart (leftPart z))) x))
  (ZFSet.prod (ZFSet.prod (pool N) ZFSet.omega) d.B)

theorem gateLedger_mem : gateLedger d ∈ N := by
  have h := d.model
  have a := ((Term.param (pool_mem h)).product (Term.param h.infinity) h).product
    (Term.param d.labels_mem) h (k := 0)
  refine (a.comprehend h (fun _ z => ∃ x ∈ N,
    Solves d (leftPart (leftPart z)) x ∧
      rightPart z = d.name (inputs (leftPart (leftPart z)) (num (rightPart (leftPart z))) x))
    ?_).closed Fin.elim0 (fun i => Fin.elim0 i)
  apply Hierarchy.exValue
  have key := (first N 0).weaken.leftPart h
  have p := key.leftPart h
  have i := (key.rightPart h).num h
  have x := first N 1
  exact (solves_def d p x).and (((first N 0).weaken.rightPart h).eq
    (d.name_term (inputs_term h p i x)))

theorem gateLookup (P : Program N) (i : ℕ) (op : 2 ≤ opcode P.raw i) (a : V) :
    ZFSet.pair (ZFSet.pair P.raw (nat i)) a ∈ gateLedger d ↔ a = (P.gateLabel d i).val := by
  simp only [gateLedger,ZFSet.mem_sep,ZFSet.pair_mem_prod,leftPart_pair,rightPart_pair,num_nat]
  constructor
  · rintro ⟨_,y,_,ey,rfl⟩
    exact congrArg d.name (((matches_refl P.raw i).agree ey (P.result d) P.founded).2 op)
  rintro rfl
  exact ⟨⟨⟨code_mem d.model P.inside,nat_mem_omega _⟩,(P.gateLabel d i).property⟩,
    P.values d,P.values_mem d,P.result d,rfl⟩

theorem gateLabels_mem (h : TransitiveZF W) (inc : N ⊆ W)
    (f : ℕ → Program N) (k : ℕ → ℕ)
    (mf : omegaGraph (fun i => (f i).raw) ∈ W) (mk : MapCode W k)
    (op : ∀ i, 3 ≤ opcode (f i).raw (k i)) :
    omegaGraph (fun i => ((f i).gateLabel d (k i)).val) ∈ W := by
  apply omegaGraph_of_term h
  apply Term.of_graph (fun _ _ => inc (d.model.transitive d.labels_mem (Subtype.property _)))
  have j := (first W 0).num h
  have p := (Term.param mf).readAt j h
  have v := apply_number h (f := k) mk j
  apply (((p.pair v h).weaken.pair (first W 1) h).mem (Term.param (inc (gateLedger_mem d)))).congr
  intro z _
  let i := num (drop z 0)
  change ZFSet.pair (ZFSet.pair (readAt _ i) (nat (k i))) (z 0) ∈ gateLedger d ↔
    z 0 = ((f i).gateLabel d (k i)).val
  rw [readAt_graph]
  exact gateLookup d _ _ (le_trans (by decide : 2 ≤ 3) (op i)) _

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Program
