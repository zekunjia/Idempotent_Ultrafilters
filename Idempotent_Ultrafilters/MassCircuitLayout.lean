module

public import Idempotent_Ultrafilters.MassCircuitRoot

/-! # Ground presentations of countable families of tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law.Orbit

set_option synthInstance.maxSize 512

variable {c : Word ↪ ℕ} {C : Listing}

/-- The specification refers only to the syntax and to ordinary Boolean
tests on arbitrary samples. It involves neither the charge nor a measure.
Each listed term has a separate code in the small universe. -/
structure Presentation (N W : Set V) (c : Word ↪ ℕ) (C : Listing) where
  program : ℕ → Program N
  available : omegaGraph (fun i => (program i).raw) ∈ W
  repeats : ∀ i j, C.term i = C.term j → Matches (program i).raw (program j).raw 0 0
  truth : ℕ → ℕ → Law.Sample → Prop
  empty : ∀ i k, opcode (program i).raw k = 0 → ∀ z, ¬ truth i k z
  atom : ∀ i k, opcode (program i).raw k = 1 →
    ∃ w, port (program i).raw k 0 = c w ∧ ∀ z, truth i k z ↔ z.1 w = true
  nor : ∀ i k, opcode (program i).raw k = 2 → ∀ z,
    truth i k z ↔ ¬ ∃ m, truth i (port (program i).raw k m) z
  oracle : ∀ i k, 3 ≤ opcode (program i).raw k →
    ∃ j, Matches (program i).raw (program j).raw k 0 ∧ ∀ z, truth i k z ↔ z.2 j = true
  test : ∀ i m z, Consistent C z.2 → (truth i (port (program i).raw 0 m) z ↔ C.tests i z m = true)

namespace Presentation

variable (L : Presentation N W c C) (d : System N W v R)

noncomputable def labels (i : ℕ) := (L.program i).tag d

theorem labels_mem (h : TransitiveZF W) (inc : N ⊆ W) :
    omegaGraph (fun i => (L.labels d i).val) ∈ W :=
  Program.tags_mem d h inc _ L.available

theorem coherent (i j : ℕ) (e : C.term i = C.term j) : L.labels d i = L.labels d j :=
  (L.program i).tag_eq d _ (L.repeats i j e)

def outcome (i k : ℕ) : Set (Sheet d.B) :=
  {y | L.truth i k (sample c (L.labels d) y)}

theorem atom_outcome (i k : ℕ) (op : opcode (L.program i).raw k = 1) :
    d.Meaning (d.seed (port (L.program i).raw k 0)) (L.outcome d i k) := by
  obtain ⟨w,a,t⟩ := L.atom i k op
  rw [a]
  apply (d.seed_visible (c w)).meaning.congr
  exact Eventually.of_forall fun y => (t (sample c (L.labels d) y)).symm

theorem oracle_outcome (i k : ℕ) (op : 3 ≤ opcode (L.program i).raw k) :
    d.Meaning (d.answer (d.name (inputs (L.program i).raw k ((L.program i).values d))))
      (L.outcome d i k) := by
  obtain ⟨j,e,t⟩ := L.oracle i k op
  rw [(L.program i).tag_at d e]
  apply (d.answer_visible ((L.program j).tag d)).meaning.congr
  exact Eventually.of_forall fun y => (t (sample c (L.labels d) y)).symm

end Presentation

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
