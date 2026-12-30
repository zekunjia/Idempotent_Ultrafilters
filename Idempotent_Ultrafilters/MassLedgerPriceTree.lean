module

public import Idempotent_Ultrafilters.MassLedgerPriceProgram

/-! # Uniform Borel-tree keys for the program price table -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Circuit Layout Layout.External
open scoped Classical

set_option synthInstance.maxSize 512

variable {N : Set V} {B L : V} {μ : ProbabilityMeasure (Signals N B)}

namespace Price

/-- No choices of programs have to be made when a whole sequence of
trees is priced. Each tree is placed in the same test slot. -/
noncomputable def raw (q : Circuit.Tree ℕ) := code (testsMatrix (fun _ _ => q))

noncomputable def slot (p : V) := port p (port directoryTable.raw 1 1) 0

noncomputable def treeKey (b : V) (q : Circuit.Tree ℕ) :=
  System.GroundMass.key b (raw q) (slot (raw q))

variable {k : ℕ} {q : Env k → Circuit.Tree ℕ} {p : Env k → V}

theorem raw_term (h : TransitiveZF N) (e : Term N fun u => Layout.Ground.borelCode (q u)) :
    Term N fun u => raw (q u) := by
  have m : Term N fun u => Layout.Ground.labels (fun _ _ => q u) := by
    apply Term.graph_by h
    have j := (split_term h ((first N k).num h)).2
    simpa only [Layout.Ground.borelCode,readAt_graph,nodeAt] using e.weaken.readAt j h
  apply Term.graph_by h
  apply Term.graph_by h
  exact Layout.Ground.matrix_num h (f := fun u _ _ => q (drop (drop u)))
    m.weaken.weaken ((first N k).num h).lift ((first N (k+1)).num h)

theorem slot_term (h : TransitiveZF N) (e : Term N p) : Number N fun u => slot (p u) :=
  port_term h e (Layout.constant h _) (Layout.constant h _)

theorem realize (h : TransitiveZF N) {q : Circuit.Tree ℕ} (b : Layout.Ground.borelCode q ∈ N) :
    ∃ P : Program N, P.raw = raw q ∧
      System.GroundMass.body P (slot (raw q)) = {z | q.holds z.1 z.2} := by
  let f : External.Family := fun _ _ => q
  have m := (raw_term (q := fun _ => q) h (Term.param b)).closed Fin.elim0
    (fun i => Fin.elim0 i)
  let P : Program N := ⟨testsMatrix f,m,tests_founded f,(testsTable f).root⟩
  refine ⟨P,rfl,Set.ext fun z => ?_⟩
  simpa only [Program.test,decide_eq_true_eq,System.GroundMass.body,mem_ofPred_eq] using!
    reads_test f z 0 0

def Programs (h : TransitiveZF N) (μ : ProbabilityMeasure (Signals N B)) (L : V) : Prop :=
  ∀ t : ℕ → Member B, labels t ∈ N → ∀ (P : Program N) (i m n : ℕ),
    System.GroundMass.key (labels t) P.raw i m n ∈ L ↔
      frac m n < μ.toMeasure.real (Indexing.project h t ⁻¹' System.GroundMass.body P i)

def Trees (h : TransitiveZF N) (μ : ProbabilityMeasure (Signals N B)) (L : V) : Prop :=
  ∀ t : ℕ → Member B, labels t ∈ N → ∀ q : Circuit.Tree ℕ, Layout.Ground.borelCode q ∈ N →
    ∀ m n : ℕ, treeKey (labels t) q m n ∈ L ↔
      frac m n < μ.toMeasure.real (Indexing.project h t ⁻¹' {z | q.holds z.1 z.2})

theorem Programs.trees {h : TransitiveZF N} (a : Programs h μ L) : Trees h μ L := by
  intro t mt q b m n
  obtain ⟨P,e,u⟩ := realize h b
  rw [treeKey,← u]
  simpa only [e] using a t mt P (slot (raw q)) m n

end Price

/-- The very same internal set answers comparisons for *all* internal
blocks and all path-coded Borel tests, as well as all program outputs. -/
theorem Ground.borel_prices (g : Ground N B μ) (h : TransitiveZF N) (hc : InternalChoice N)
    (hm : N.Countable) (mb : B ∈ N) :
    ∃ L ∈ N, Price.Programs h μ L ∧ Price.Trees h μ L := by
  obtain ⟨L,mL,a⟩ := g.program_prices h hc hm mb
  exact ⟨L,mL,a,Price.Programs.trees a⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
