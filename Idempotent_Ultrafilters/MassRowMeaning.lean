module

public import Idempotent_Ultrafilters.MassRowVisible

/-! # Interpreting Boolean operations modulo null sets -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

structure Meaning (d : System N W v R) (s : V) (A : Set (Sheet d.B)) : Prop where
  repr : ∃ P, d.Visible s P ∧ A =ᵐ[d.law.toMeasure] P

variable {d : System N W v R} {s t : V} {A C : Set (Sheet d.B)}

set_option synthInstance.maxSize 512

theorem Visible.meaning (h : d.Visible s A) : d.Meaning s A := ⟨A,h,Eventually.of_forall fun _ => Iff.rfl⟩

theorem Meaning.event (u : d.Meaning s A) : d.stage.Event s := by
  obtain ⟨_,h,_⟩ := u.repr
  exact h.event

theorem Meaning.nullMeasurable (u : d.Meaning s A) : NullMeasurableSet A d.law.toMeasure := by
  obtain ⟨P,h,e⟩ := u.repr
  exact ⟨P,Law.Cube.measurable h.clopen,e⟩

theorem Meaning.volume_eq (u : d.Meaning s A) :
    d.law.toMeasure.real A = volume d.w s := by
  obtain ⟨_,h,e⟩ := u.repr
  exact (measureReal_congr e).trans h.volume_eq

theorem Meaning.congr (u : d.Meaning s A) (f : A =ᵐ[d.law.toMeasure] C) :
    d.Meaning s C := by
  obtain ⟨P,h,e⟩ := u.repr
  exact ⟨P,h,f.symm.trans e⟩

theorem Meaning.diff (u : d.Meaning s A) (z : d.Meaning t C) :
    d.Meaning (Mass.diff s t) (A \ C) := by
  obtain ⟨P,h,e⟩ := u.repr
  obtain ⟨Q,g,f⟩ := z.repr
  refine ⟨P \ Q,h.diff g,?_⟩
  filter_upwards [e,f] with y ey fy
  exact and_congr ey (not_congr fy)

theorem Meaning.join (u : d.Meaning s A) (z : d.Meaning t C) :
    d.Meaning (Mass.join s t) (A ∪ C) := by
  obtain ⟨P,h,e⟩ := u.repr
  obtain ⟨Q,g,f⟩ := z.repr
  refine ⟨P ∪ Q,h.join g,?_⟩
  filter_upwards [e,f] with y ey fy
  exact or_congr ey fy

theorem Meaning.below (u : d.Meaning s A) (z : d.Meaning t C) (b : Below d.w s t) :
    A ≤ᵐ[d.law.toMeasure] C := by
  have a := u.diff z
  apply ae_subset.mpr
  apply (measureReal_eq_zero_iff (measure_ne_top d.law.toMeasure _)).mp
  rw [a.volume_eq]
  apply tendsto_nhds_unique (a.event.2.tendsto d.model d.stage.alg d.charge)
  simp only [readAt_diff]
  exact b

theorem Meaning.unique (u : d.Meaning s A) (z : d.Meaning s C) :
    A =ᵐ[d.law.toMeasure] C :=
  eventuallySubset_antisymm_iff.mpr
    ⟨u.below z (Below.refl d.model d.charge _),z.below u (Below.refl d.model d.charge _)⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
