module

public import Idempotent_Ultrafilters.MassCircuitTable

/-! # Root labels and their availability in larger models -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

structure Program (N : Set V) where
  matrix : ℕ → ℕ → ℕ
  inside : code matrix ∈ N
  founded : WellFounded (edge (code matrix))
  root : 3 ≤ opcode (code matrix) 0

namespace Program

variable (P : Program N) (d : System N W v R)

noncomputable abbrev raw := code P.matrix

noncomputable def values : V := (solution d P.inside P.founded).choose

theorem values_mem : P.values d ∈ N := (solution d P.inside P.founded).choose_spec.1

theorem result : Solves d P.raw (P.values d) := (solution d P.inside P.founded).choose_spec.2

noncomputable def tag : Member d.B :=
  ⟨_,((P.result d).label P.inside (P.values_mem d) P.founded 0).1⟩

theorem tag_row (m : ℕ) :
    row N (coords N d.H) (P.tag d).val m = readAt (P.values d) (port P.raw 0 m) :=
  ((P.result d).label P.inside (P.values_mem d) P.founded 0).2 m

theorem tag_at {Q : Program N} {k : ℕ} (e : Matches P.raw Q.raw k 0) :
    d.name (inputs P.raw k (P.values d)) = (Q.tag d).val := by
  have a : 2 ≤ opcode P.raw k := by
    obtain ⟨_,b,c⟩ := e
    rw [(c _ _ b).1]
    exact le_trans (by decide : 2 ≤ 3) Q.root
  exact congrArg d.name ((e.agree (P.result d) (Q.result d) P.founded).2 a)

theorem tag_eq (Q : Program N) (e : Matches P.raw Q.raw 0 0) : P.tag d = Q.tag d :=
  Subtype.ext (P.tag_at d e)

/-- The enumeration is only assumed internal in the outer universe. -/
theorem tags_mem (h : TransitiveZF W) (inc : N ⊆ W) (u : ℕ → Program N)
    (hu : omegaGraph (fun i => (u i).raw) ∈ W) :
    omegaGraph (fun i => ((u i).tag d).val) ∈ W := by
  apply omegaGraph_of_term h
  apply Term.of_graph (fun _ _ => inc (d.model.transitive d.labels_mem (Subtype.property _)))
  have p := (Term.param hu).readAt ((first W 0).num h) h
  apply ((p.weaken.pair (first W 1) h).mem (Term.param (inc (ledger_mem d)))).congr
  intro z _
  let i := num (drop z 0)
  change ZFSet.pair (readAt _ i) (z 0) ∈ ledger d ↔ z 0 = ((u i).tag d).val
  rw [readAt_graph]
  exact ((u i).result d).lookup (code_mem d.model (u i).inside) ((u i).values_mem d)
    (u i).founded (le_trans (by decide : 2 ≤ 3) (u i).root) _

end Program

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
