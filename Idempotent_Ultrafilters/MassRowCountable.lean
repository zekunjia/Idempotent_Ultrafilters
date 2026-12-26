module

public import Idempotent_Ultrafilters.MassRowMeaning
public import Idempotent_Ultrafilters.MassInitialCover
public import Idempotent_Ultrafilters.MassAtom

/-! # Countable unions of observations with internal event lists -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

variable {d : System N W v R} {s t : V} {A C : Set (Sheet d.B)}

set_option synthInstance.maxSize 512

theorem visible_empty (d : System N W v R) : d.Visible (constant ∅) ∅ := by
  have a := d.stage.alg.diff _ d.stage.alg.univ _ d.stage.alg.univ
  rw [show d.stage.X \ d.stage.X = ∅ by ext; simp] at a
  exact ⟨d.stage.constant_event a,isClopen_empty,by intro i x _; simp⟩

theorem visible_all (d : System N W v R) : d.Visible (constant d.stage.X) univ :=
  ⟨d.stage.constant_event d.stage.alg.univ,isClopen_univ,fun i x hx => by
    rw [readAt_constant]; exact iff_of_true (mem_univ _) hx⟩

theorem Meaning.compl (h : d.Meaning s A) :
    d.Meaning (Mass.diff (constant d.stage.X) s) Aᶜ := by
  simpa only [compl_eq_univ_sdiff] using d.visible_all.meaning.diff h

variable {P : ℕ → Set (Sheet d.B)}

theorem Meaning.part (h : ∀ j, d.Meaning (readAt t j) (P j)) (n : ℕ) :
    d.Meaning (initial d.stage.X t n) (⋃ j < n, P j) := by
  induction n with
  | zero =>
    rw [initial_zero]
    simpa using d.visible_empty.meaning
  | succ n ih =>
    rw [d.stage.initial_succ (fun j => (h j).event),Set.biUnion_lt_succ]
    exact ih.join (h n)

theorem Meaning.iUnion (mt : t ∈ N) (h : ∀ j, d.Meaning (readAt t j) (P j)) :
    ∃ s, d.Meaning s (⋃ j, P j) ∧ ∀ j, Below d.w (readAt t j) s := by
  have ev (i) := (h i).event
  have seq : omegaGraph (initial d.stage.X t) ∈ N :=
    omegaGraph_of_term d.model
      (initial_term d.model (Term.param d.stage.alg.space) (Term.param mt)
        ((first N 0).num d.model))
  obtain ⟨s,hs,upper,cv⟩ := Space.continuous_join (d.choice.dependentChoice d.model)
    seq (d.stage.initial_event ev) (fun _ _ l => initial_mono l)
  have b (i) : Below d.w (readAt t i) s := by
    have a := upper (i+1)
    rw [d.stage.initial_succ ev] at a
    exact (Below.join_right d.model d.charge _ _).trans a d.model d.stage.alg d.charge
      (ev i).2 ((d.stage.initial_event ev i).join (ev i)).2 hs.2
  obtain ⟨Q,q⟩ := d.visible hs
  refine ⟨s,⟨Q,q,?_⟩,b⟩
  apply ae_eq_of_ae_subset_of_measure_ge _ _ (NullMeasurableSet.iUnion
    (fun j => (h j).nullMeasurable)) (measure_ne_top d.law.toMeasure _)
  · filter_upwards [ae_all_iff.mpr (fun j => (h j).below q.meaning (b j))] with y hy
    intro ey
    obtain ⟨j,ej⟩ := mem_iUnion.mp ey
    exact hy j ej
  · rw [← ofReal_measureReal (measure_ne_top d.law.toMeasure Q),
      ← ofReal_measureReal (measure_ne_top d.law.toMeasure (⋃ j, P j)),q.volume_eq]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_tendsto cv
    refine Eventually.of_forall fun n => ?_
    change volume d.w _ ≤ _
    rw [← (Meaning.part h n).volume_eq]
    exact measureReal_mono (iUnion₂_subset fun i _ => subset_iUnion P i)

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
