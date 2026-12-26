module

public import Idempotent_Ultrafilters.MassRowAtoms
public import Idempotent_Ultrafilters.MassRealizePairs

/-! # Returning translated rows to the origin -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

variable (d : System N W v R) (g : Member (masks N)) (a : Member d.B)

noncomputable def transfer : d.stage.Shift :=
  d.stage.pullShift (turn_map d.model d.universe_mem g.property)
    (turn_into d.model d.universe_mem g.property)
    (fun _ ex => turn_involution d.model g.property ex)
    (fun _ ea => turn_active d.model d.universe_mem d.sub g.property ea)
    (d.valid.1 _ g.property)

noncomputable def moved (m : ℕ) :=
  (d.transfer g).act (row N (coords N d.H) a.val m)

theorem moved_event (m : ℕ) : d.stage.Event (d.moved g a m) :=
  (d.transfer g).event (Visible.row d a m).event

theorem moved_mem : omegaGraph (d.moved g a) ∈ N :=
  omegaGraph_of_term d.model ((d.transfer g).internal
    (row_term d.model (Term.param (coords_mem d.model d.universe_mem))
      (Term.param (d.model.transitive d.labels_mem a.property)) ((first N 0).num d.model)))

theorem moved_label : d.name (omegaGraph (d.moved g a)) ∈ d.B ∧
    ∀ m, row N (coords N d.H) (d.name (omegaGraph (d.moved g a))) m = d.moved g a m := by
  simpa only [readAt_graph] using d.name_good (d.moved_mem g a)
    (fun m => by rw [readAt_graph]; exact d.moved_event g a m)

noncomputable def relocate : Member d.B := ⟨_,(d.moved_label g a).1⟩

theorem relocate_eq (m : ℕ) :
    row N (coords N d.H) (d.relocate g a).val m = d.moved g a m :=
  (d.moved_label g a).2 m

theorem mem_relocated {x : V} (hx : x ∈ world N d.H) (m i : ℕ) :
    x ∈ readAt (row N (coords N d.H) (d.relocate g a).val m) i ↔
    turn N d.H g.val x ∈ readAt (row N (coords N d.H) a.val m) i := by
  rw [d.relocate_eq,moved,Space.Shift.readAt_act]
  exact mem_inverse.trans (and_iff_right hx)

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
