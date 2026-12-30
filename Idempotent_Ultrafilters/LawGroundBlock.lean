module

public import Idempotent_Ultrafilters.LawGroundSeries
public import Idempotent_Ultrafilters.LawGroundMassCode

/-! # A single table for every internally enumerated block and Borel tree -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground

open ForcingName Set Words External
open scoped Classical

variable {N : Set V} {k : ℕ} {i j : Env k → ℕ} {F : External.Family}

set_option synthInstance.maxSize 512

open System.GroundMass MeasureTheory

variable {t : ℕ → Law.Term} {f : ℕ → External.Family}
variable {W : Set V} {v : Mixed.Family} {R : Set ℕ}
  (d : System N W v R) (c : Series N t f)

noncomputable def point (h : TransitiveZF N) (n : ℕ) : Position N :=
  let L := compile h (c.each n)
  let e : L.live 0 := (exact_root h (c.each n)).1
  ⟨L.program h,_,(L.compiles h).query 0 e,.literal L 0 e (L.compiles h) rfl⟩

theorem point_term (h : TransitiveZF N) (n : ℕ) : (point c h n).term = t n :=
  (exact_root h (c.each n)).2

theorem block_mem :
    System.GroundMass.labels d (Position.label d ∘ point c d.model) ∈ N := by
  let h := d.model
  let U := fun n => compile h (c.each n)
  have a := internal_sequence h c (univ_real h)
  have i := (first N 0).num h
  have s := Graft.array h a.shape i
  have u := Graft.array h a.tests i
  have b := Graft.array h a.directory i
  apply omegaGraph_of_term h
  apply Term.of_graph (fun _ _ => h.transitive d.labels_mem (Subtype.property _))
  have p := matrix_term h (A := fun z => U (num (z 0))) s u b
  have k := constant (k := 1) h (Nat.pair 0 0)
  apply (((p.pair k h).weaken.pair (first N 1) h).mem (Term.param (Program.gateLedger_mem d))).congr
  intro z _
  let x := point c h (num (drop z 0))
  exact Program.gateLookup d x.program x.gate (le_trans (by decide : 2 ≤ 3) x.query) _

/-- A Boolean tree over an enumerated block uses only the path labels
of that single tree, not a choice of circuits. -/
noncomputable def borelCode (q : Tree ℕ) := omegaGraph fun i =>
  nat (symbol (walk q (Encoding.path i)))

theorem borel_realize (h : TransitiveZF N) {q : Tree ℕ} (b : borelCode q ∈ N) :
    ∃ (P : Program N) (i : ℕ), body P i = {z | q.holds z.1 z.2} := by
  let g : External.Family := fun _ _ => q
  have m : labels g ∈ N := by
    apply omegaGraph_of_term h
    exact Graft.array h b (split_term h ((first N 0).num h)).2
  let P : Program N := ⟨_,table h (testsMatrix g)
    (matrix_num (f := fun _ => g) h (Term.param m)),tests_founded g,(testsTable g).root⟩
  refine ⟨P,port P.raw (port directoryTable.raw 1 1) 0,Set.ext fun z => ?_⟩
  simpa only [Program.test,decide_eq_true_eq,body,mem_ofPred_eq] using! reads_test g z 0 0

include c in
theorem price_borel (hm : N.Countable) (hv : univ ∈ v) {q : Tree ℕ} (b : borelCode q ∈ N) :
    ∃ (P : Program N) (i : ℕ),
      body P i = {z | q.holds z.1 z.2} ∧ ∀ m n,
      key (System.GroundMass.labels d (Position.label d ∘ point c d.model)) P.raw i m n ∈ System.GroundMass.ledger d ↔
        frac m n < (LiteralCharge.law d).toMeasure.real
          (LiteralCharge.observe d (point c d.model) ⁻¹' {z | q.holds z.1 z.2}) := by
  obtain ⟨P,i,e⟩ := borel_realize d.model b
  refine ⟨P,i,e,fun m n => ?_⟩
  rw [← e]
  exact literal d hm hv _ (block_mem d c) P i m n

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground
