module

public import Idempotent_Ultrafilters.MassCircuitMatch

/-! # Total event semantics for well-founded programs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

variable {d : System N W v R} {p x : V}

theorem inputs_mem (h : TransitiveZF N) (mp : p ∈ N) (mx : x ∈ N) (i : ℕ) :
    inputs p i x ∈ N :=
  (inputs_term h (Term.param mp) (i := fun _ => i) (Term.param (nat_mem_model h i))
    (Term.param mx)).closed Fin.elim0 (fun i => Fin.elim0 i)

@[simp] theorem input_at (p : V) (i : ℕ) (x : V) (j : ℕ) :
    readAt (inputs p i x) j = readAt x (port p i j) := readAt_graph _ j

theorem Solves.event (e : Solves d p x) (mp : p ∈ N) (mx : x ∈ N)
    (wf : WellFounded (edge p)) (i : ℕ) : d.stage.Event (readAt x i) := by
  induction i using wf.induction with
  | h i ih =>
    rw [e i,step]
    split
    · exact d.visible_empty.event
    split
    · exact (d.seed_visible _).event
    have m := inputs_mem d.model mp mx i
    split
    · obtain ⟨_,vis⟩ := d.visible (d.merge_least m).1
      exact vis.meaning.compl.event
    · have b := d.name_good m (fun j => by rw [input_at]; exact ih _ ⟨by omega,j,rfl⟩)
      exact (d.answer_visible ⟨_,b.1⟩).event

theorem Solves.label (e : Solves d p x) (mp : p ∈ N) (mx : x ∈ N)
    (wf : WellFounded (edge p)) (i : ℕ) :
    d.name (inputs p i x) ∈ d.B ∧
      ∀ j, row N (coords N d.H) (d.name (inputs p i x)) j = readAt x (port p i j) := by
  simpa only [input_at] using d.name_good (inputs_mem d.model mp mx i)
    (fun j => by rw [input_at]; exact e.event mp mx wf _)

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
