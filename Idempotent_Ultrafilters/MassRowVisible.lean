module

public import Idempotent_Ultrafilters.MassBoundSupply

/-! # Clopen observations of internal events and their exact probabilities -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

noncomputable abbrev stage (d : System N W v R) : Space N :=
  space d.model d.universe_mem d.labels_mem d.charge

/-- An event in the charge algebra read at the current approximation
index, using just finitely many bits of the sheet. -/
structure Visible (d : System N W v R) (t : V) (A : Set (Sheet d.B)) : Prop where
  event : d.stage.Event t
  clopen : IsClopen A
  readout : ∀ i, ∀ x ∈ world N d.H, read N d.H d.B i x ∈ A ↔ x ∈ readAt t i

variable {d : System N W v R} {s t : V} {A C : Set (Sheet d.B)}

theorem Visible.volume_eq (u : d.Visible s A) :
    d.law.toMeasure.real A = volume d.w s := by
  have r := d.reads.side_real d.model d.universe_mem d.labels_mem d.sub d.valid
    (origin d.model) A u.clopen
  have eq (i : ℕ) : ZFSet.sep (fun x => read N d.H d.B i x ∈ A) (world N d.H) = readAt s i := by
    ext x
    rw [ZFSet.mem_sep]
    constructor
    · exact fun z => (u.readout i x z.1).mp z.2
    intro e
    have hx := d.stage.alg.sub _ (u.event.2.2.1 i) e
    exact ⟨hx,(u.readout i x hx).mpr e⟩
  simp only [eq] at r
  exact tendsto_nhds_unique r ((u.event.2.tendsto d.model d.stage.alg d.charge).mono_left
    (Ultrafilter.of_le _))

theorem Visible.diff (u : d.Visible s A) (z : d.Visible t C) :
    d.Visible (Mass.diff s t) (A \ C) := by
  refine ⟨u.event.diff z.event,u.clopen.diff z.clopen,?_⟩
  intro i x hx
  rw [readAt_diff,ZFSet.mem_sdiff,Set.mem_sdiff,u.readout i x hx,z.readout i x hx]

theorem Visible.join (u : d.Visible s A) (z : d.Visible t C) :
    d.Visible (Mass.join s t) (A ∪ C) := by
  refine ⟨u.event.join z.event,u.clopen.union z.clopen,?_⟩
  intro i x hx
  rw [readAt_join,ZFSet.mem_union,mem_union,u.readout i x hx,z.readout i x hx]

theorem Visible.row (d : System N W v R) (t : Member d.B) (m : ℕ) :
    d.Visible (Mass.row N (coords N d.H) t.val m)
      {y | y (.inr (t,some m)) = true} := by
  have h := d.model
  have inside := (row_term h (Term.param (coords_mem h d.universe_mem))
    (Term.param (h.transitive d.labels_mem t.property)) (m := fun _ => m)
    (Term.param (nat_mem_model h m))).closed Fin.elim0 (fun j => Fin.elim0 j)
  refine ⟨⟨inside,d.valid.2.1 _ t.property m⟩,?_,?_⟩
  · have f : Continuous (fun y : Sheet d.B => y (.inr (t,some m))) := continuous_apply _
    exact (isClopen_discrete {true}).preimage f
  · intro i x _
    simp only [mem_ofPred_eq,read,decide_eq_true_eq]

theorem visible (d : System N W v R) (a : d.stage.Event s) :
    ∃ A, d.Visible s A := by
  obtain ⟨t,b,eq⟩ := rows_exact d.model d.choice d.universe_mem d.hered d.labels_mem
    d.charge d.full (fun _ => s) (constant_mem d.model a.1) (fun _ => a)
  have u := Visible.row d ⟨t,b⟩ 0
  change d.Visible (Mass.row N (coords N d.H) t 0) _ at u
  rw [eq] at u
  exact ⟨_,u⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
