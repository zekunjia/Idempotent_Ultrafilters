module

public import Idempotent_Ultrafilters.LawSingleCoverage

/-! # A Borel conull collection of samples admitting internal readings -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter Words

set_option synthInstance.maxSize 512

/-- A projection of a conull set need not itself have been given as a
Borel predicate. Compact cores still give a Borel subset of full mass. -/
theorem conull_image {Λ Ω : Type*} [MetricSpace Λ] [CompactSpace Λ]
    [MeasurableSpace Λ] [BorelSpace Λ] [TopologicalSpace Ω] [T2Space Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {ν : ProbabilityMeasure Λ}
    {P : Λ → Prop} {f : Λ → Ω} (hf : Continuous f) (a : ∀ᵐ x ∂ν.toMeasure, P x) :
    ∃ U : Set Ω, MeasurableSet U ∧ (ν.map f).toMeasure U = 1 ∧ U ⊆ f '' {x | P x} := by
  have big : {x | P x} =ᵐ[ν.toMeasure] univ := ae_eq_univ.mpr (ae_iff.mp a)
  have hm : NullMeasurableSet {x | P x} ν.toMeasure := nullMeasurableSet_univ.congr big.symm
  choose K hs hc he using fun n : ℕ => Law.compact_inside hm
    (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  let U := ⋃ n, f '' K n
  have mu : MeasurableSet U := MeasurableSet.iUnion fun n => ((hc n).image hf).measurableSet
  refine ⟨U,mu,?_,iUnion_subset fun n => image_mono (hs n)⟩
  have large (n : ℕ) : 1 - 1 / ((n : ℝ) + 1) ≤ (ν.map f).toMeasure.real U := by
    have bound := he n
    rw [measureReal_congr big,probReal_univ] at bound
    rw [measureReal_def,ProbabilityMeasure.map_apply' _ hf.measurable.aemeasurable mu]
    apply (sub_le_iff_le_add.mpr bound.le).trans
    exact measureReal_mono (fun z hz => mem_iUnion.mpr ⟨n,mem_image_of_mem _ hz⟩)
  have one : (1 : ℝ) ≤ (ν.map f).toMeasure.real U := by
    simpa only [sub_zero] using le_of_tendsto
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat
        (𝕜 := ℝ))) (Eventually.of_forall large)
  apply le_antisymm prob_le_one
  simpa only [ENNReal.ofReal_one,ofReal_measureReal (measure_ne_top (ν.map f).toMeasure U)] using
    ENNReal.ofReal_le_ofReal one

variable {N W : Set V} {v : Mixed.Family} {R X : Set ℕ} {c : Word ↪ ℕ}
  {C : Law.Orbit.Listing} {d : System N W v R}

theorem System.Complete.borel {s : ℕ → Member d.B} {T : Law.Tests}
    (f : d.Complete s) (hm : N.Countable) (hx : X ∈ v) (e : Interprets d.law c s T) :
    ∃ U : Set Law.Sample, MeasurableSet U ∧ (d.law.map (sample c s)).toMeasure U = 1 ∧
      ∀ z ∈ U, d.Single s c T X z := by
  let : Countable (Member d.B) := countable_member d.model hm d.labels_mem
  let _ : MetricSpace (Sheet d.B) := TopologicalSpace.metrizableSpaceMetric _
  have cont : Continuous (sample c s) :=
    (continuous_pi fun _ => continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)
  obtain ⟨U,mu,eu,sub⟩ := conull_image cont (f.single hm hx e)
  refine ⟨U,mu,eu,?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := sub hz
  exact hy

theorem Circuit.Presentation.single (L : Presentation N W c C)
    (hm : N.Countable) (hx : X ∈ v) (f : d.Complete (L.labels d)) :
    ∃ U : Set Law.Sample, MeasurableSet U ∧ (L.marginal d).toMeasure U = 1 ∧
      ∀ z ∈ U, d.Single (L.labels d) c C.tests X z :=
  f.borel hm hx (L.interprets d)

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
