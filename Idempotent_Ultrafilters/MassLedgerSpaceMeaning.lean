module

public import Idempotent_Ultrafilters.MassLedgerSpaceBool

/-! # Selected joins represent countable unions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Filter
open scoped Classical Topology

variable {N : Set V}

set_option synthInstance.maxSize 512

namespace Realization

variable {d : Model N} {z : Realization d} {s t : V} {A C : Set d.Sample}

variable {P : ℕ → Set (d.Sample)}

theorem Meaning.part (h : ∀ j, z.Meaning (readAt t j) (P j)) (n : ℕ) :
    z.Meaning (initial d.stage.X t n) (⋃ j < n, P j) := by
  induction n with
  | zero =>
    rw [initial_zero]
    simpa using z.meaning_empty
  | succ n ih =>
    rw [d.stage.initial_succ (fun j => (h j).event),Set.biUnion_lt_succ]
    exact ih.join (h n)

theorem Meaning.iUnion (mt : t ∈ N) (h : ∀ j, z.Meaning (readAt t j) (P j)) :
    ∃ s, z.Meaning s (⋃ j, P j) ∧ ∀ j, Below d.w (readAt t j) s := by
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
  let Q := {y | z.eval s y = true}
  have q : z.Meaning s Q := z.meaning hs
  refine ⟨s,q.congr (?_),b⟩
  symm
  apply ae_eq_of_ae_subset_of_measure_ge _ _ (NullMeasurableSet.iUnion
    (fun j => (h j).nullMeasurable)) (measure_ne_top z.law.toMeasure _)
  · filter_upwards [ae_all_iff.mpr (fun j => (h j).below q (b j))] with y hy
    intro ey
    obtain ⟨j,ej⟩ := mem_iUnion.mp ey
    exact hy j ej
  · rw [← ofReal_measureReal (measure_ne_top z.law.toMeasure Q),
      ← ofReal_measureReal (measure_ne_top z.law.toMeasure (⋃ j, P j)),q.volume_eq]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_tendsto cv
    refine Eventually.of_forall fun n => ?_
    change volume d.w _ ≤ _
    rw [← (Meaning.part h n).volume_eq]
    exact measureReal_mono (iUnion₂_subset fun i _ => subset_iUnion P i)

theorem Meaning.merge {P : ℕ → Set (d.Sample)} (mt : t ∈ N)
    (h : ∀ i, z.Meaning (readAt t i) (P i)) : z.Meaning (d.merge t) (⋃ i, P i) := by
  have e := d.merge_least mt
  let Q := {y | z.eval (d.merge t) y = true}
  have q : z.Meaning (d.merge t) Q := z.meaning e.1
  obtain ⟨r,mz,bz⟩ := Meaning.iUnion mt h
  have b : Below d.w (d.merge t) r := by
    apply e.2.2 _ mz.event
    intro s hs
    obtain ⟨j,rfl⟩ := (ZFSet.mem_sep.mp hs).2
    exact bz j
  have a (j) : P j ≤ᵐ[z.law.toMeasure] Q :=
    (h j).below q (e.2.1 _ (ZFSet.mem_sep.mpr
      ⟨(d.mem_events _).mpr (h j).event,j,rfl⟩))
  apply q.congr
  refine eventuallySubset_antisymm_iff.mpr ⟨q.below mz b,?_⟩
  filter_upwards [ae_all_iff.mpr a] with y hy
  intro ey
  obtain ⟨j,ej⟩ := mem_iUnion.mp ey
  exact hy j ej

end Realization

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
