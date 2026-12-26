module

public import Idempotent_Ultrafilters.LawCubeJoint

/-!
# Finite approximation in the old variables

The same approximation of an old event works in every extension of the
old marginal. Thus convergence on finite cylinders implies convergence
on a product of an arbitrary old measurable event and a clopen event
in the new coordinates.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ENNReal symmDiff

namespace Idempotent_Ultrafilters.Law.Cube

variable {O G ι : Type*} {ν : ProbabilityMeasure (O → Bool)}

theorem approximate {B : Set (O → Bool)} (hb : MeasurableSet B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U, IsClopen U ∧ (ν : Measure (O → Bool)).real (U \ B) < ε ∧
      (ν : Measure (O → Bool)).real (B \ U) < ε := by
  have hu : ∃ D : Set (Set (O → Bool)), D.Countable ∧
      D ⊆ measurableCylinders (fun _ => Bool) ∧ (ν : Measure (O → Bool)) (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr (univ_mem_measurableCylinders _),
      by simp⟩
  obtain ⟨U,hc,he⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hu generateFrom_measurableCylinders.symm hb
    (ENNReal.ofReal_pos.mpr hε)
  have g : (ν : Measure (O → Bool)).real (U ∆ B) < ε := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr he
    rw [ENNReal.toReal_ofReal hε.le] at h
    exact h
  exact ⟨U, cylinder_clopen hc,
    lt_of_le_of_lt (measureReal_mono (show U \ B ⊆ U ∆ B from subset_union_left)) g,
    lt_of_le_of_lt (measureReal_mono (show B \ U ⊆ U ∆ B from subset_union_right)) g⟩

variable {π : ProbabilityMeasure (Pair O G)} {l : Filter ι} [l.NeBot]
    {P : ι → ProbabilityMeasure (Pair O G)}

theorem Converges.mixed (h : Converges P l π)
    (he : ∀ᶠ i in l, Extends ν (P i)) {B : Set (O → Bool)} (hb : MeasurableSet B)
    {K : Set (G → Bool)} (hk : IsClopen K) :
    Tendsto (fun i => (P i : Measure (Pair O G)).real (B ×ˢ K)) l
      (𝓝 ((π : Measure (Pair O G)).real (B ×ˢ K))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : 0 < ε / 3 := by linarith
  obtain ⟨U,hu,h₁,h₂⟩ := approximate (ν := ν) hb ht
  have hm := measurable hu
  have hv : IsClopen (U ×ˢ K) := ⟨hu.1.prod hk.1, hu.2.prod hk.2⟩
  have hlim : Tendsto (fun i => (P i : Measure (Pair O G)).real (U ×ˢ K)) l
      (𝓝 ((π : Measure (Pair O G)).real (U ×ˢ K))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (h _ hv)
  have hf := h.marginal he
  filter_upwards [he, Metric.tendsto_nhds.mp hlim (ε / 3) ht] with i hi hei
  rw [Real.dist_eq, abs_lt] at hei ⊢
  constructor
  · linarith [hi.error hb hm K, hf.error hm hb K]
  · linarith [hi.error hm hb K, hf.error hb hm K]

theorem Converges.null_mixed (h : Converges P l π)
    (he : ∀ᶠ i in l, Extends ν (P i)) {B : Set (O → Bool)} (hb : MeasurableSet B)
    {K : Set (G → Bool)} (hk : IsClopen K)
    (hz : ∀ᶠ i in l, (P i : Measure (Pair O G)) (B ×ˢ K) = 0) :
    (π : Measure (Pair O G)) (B ×ˢ K) = 0 := by
  apply (measureReal_eq_zero_iff).mp
  apply tendsto_nhds_unique (h.mixed he hb hk)
  apply tendsto_const_nhds.congr'
  filter_upwards [hz] with i hi
  exact ((measureReal_eq_zero_iff).mpr hi).symm

end Idempotent_Ultrafilters.Law.Cube
