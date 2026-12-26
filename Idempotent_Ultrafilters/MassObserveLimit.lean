module

public import Idempotent_Ultrafilters.MassObservePattern
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Borel readings of arbitrary event streams -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Law

set_option synthInstance.maxSize 512

variable {d : System N W v R} {F A : V} {f : Sheet d.B → Sample}

theorem ae_select {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U : ℕ → Set Ω} (t : Tendsto (fun n => μ.real (U n)) atTop (𝓝 0)) :
    ∃ g : ℕ → ℕ, ∀ᵐ y ∂μ, ∀ᶠ n in atTop, y ∉ U (g n) := by
  have a (n : ℕ) := (t.eventually (gt_mem_nhds
    (show 0 < (1 / 2 : ℝ) ^ n by positivity))).exists
  choose g h using a
  refine ⟨g,ae_eventually_notMem ?_⟩
  refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum
    (g := fun n => ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) ?_) ?_)
  · intro i
    change μ (U (g i)) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ i)
    rw [← ofReal_measureReal (measure_ne_top μ (U (g i)))]
    exact ENNReal.ofReal_le_ofReal (h i).le
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_lt_top

set_option maxHeartbeats 550000 in
theorem from_limit {s : V} (e : d.stage.Event s)
    (p : ∀ i, ∃ U : Set Sample, IsClopen U ∧
      d.Meaning (constant (readAt s i)) (f ⁻¹' U)) :
    ∃ U : Set Sample, MeasurableSet U ∧ d.Meaning s (f ⁻¹' U) := by
  choose U h m using p
  obtain ⟨Q,q⟩ := d.visible e
  obtain ⟨g,a⟩ := ae_select (q.meaning.error m)
  refine ⟨⋃ k : ℕ, ⋂ i ≥ k, U (g i),MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (h (g i)).isClosed.measurableSet,q.meaning.congr ?_⟩
  filter_upwards [a] with y hy
  obtain ⟨k,hk⟩ := eventually_atTop.mp hy
  simp only [mem_union,Set.mem_sdiff,mem_preimage] at hk
  simp only [mem_preimage,mem_iUnion,mem_iInter]
  constructor
  · exact fun u => ⟨k,fun i hi => by by_contra h; exact hk i hi (.inl ⟨u,h⟩)⟩
  · rintro ⟨n,t⟩
    have v := t (max n k) (le_max_left _ _)
    by_contra e
    exact hk _ (le_max_right n k) (.inr ⟨v,e⟩)

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
