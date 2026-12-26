module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith

/-!
# Mixed events under a fixed marginal

A Borel event in the old variables may have a boundary of positive mass.
Weak convergence alone does not handle such an event. A fixed first
marginal gives a common error estimate on replacing it by an open set.
This yields convergence on its product with any clopen event in the new
variables, for arbitrary filters, including ultrafilters.
-/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal

namespace Idempotent_Ultrafilters.Law

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A probability on the existing coordinates and the new coordinates. -/
abbrev Joint (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] :=
  ProbabilityMeasure (X × Y)

def Extends (ν : ProbabilityMeasure X) (π : Joint X Y) : Prop :=
  π.map Prod.fst = ν

variable {ν : ProbabilityMeasure X} {π : Joint X Y}

theorem Extends.mass (h : Extends ν π) {B : Set X} (hb : MeasurableSet B) :
    (π : Measure (X × Y)).real (Prod.fst ⁻¹' B) = (ν : Measure X).real B := by
  unfold Extends at h
  rw [← h, measureReal_def, measureReal_def, ProbabilityMeasure.map_apply' π
    measurable_fst.aemeasurable hb]

theorem Extends.split (h : Extends ν π) {B : Set X} (hb : MeasurableSet B)
    {K : Set Y} (hk : MeasurableSet K) :
    (π : Measure (X × Y)).real (B ×ˢ K) + (π : Measure (X × Y)).real (B ×ˢ Kᶜ) =
      (ν : Measure X).real B := by
  rw [← h.mass hb]
  have e : (Prod.fst ⁻¹' B : Set (X × Y)) \ (Prod.snd ⁻¹' K) = B ×ˢ Kᶜ := rfl
  rw [← e]
  exact measureReal_inter_add_sdiff (μ := (π : Measure (X × Y))) (s := Prod.fst ⁻¹' B)
    (measurable_snd hk)

theorem Extends.error (h : Extends ν π) {B U : Set X} (hb : MeasurableSet B)
    (hu : MeasurableSet U) (K : Set Y) :
    (π : Measure (X × Y)).real (U ×ˢ K) ≤ (π : Measure (X × Y)).real (B ×ˢ K) +
      (ν : Measure X).real (U \ B) := by
  rw [← h.mass (hu.diff hb)]
  have sub : U ×ˢ K ⊆ B ×ˢ K ∪ Prod.fst ⁻¹' (U \ B) := by
    intro z hz
    by_cases e : z.1 ∈ B
    · exact .inl ⟨e,hz.2⟩
    · exact .inr ⟨hz.1,e⟩
  exact (measureReal_mono sub).trans (measureReal_union_le _ _)

section Weak

variable [TopologicalSpace X] [TopologicalSpace Y] [MetrizableSpace X]
    [MetrizableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology Y]
variable {ι : Type*} {l : Filter ι} {P : ι → Joint X Y}

omit [MetrizableSpace Y] in
theorem extends_limit [l.NeBot] (hl : Tendsto P l (𝓝 π))
    (he : ∀ᶠ i in l, Extends ν (P i)) : Extends ν π := by
  have hf := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P π hl continuous_fst
  exact tendsto_nhds_unique hf (tendsto_const_nhds.congr' (he.mono fun _ h => Eq.symm h))

theorem open_eventually_gt (hl : Tendsto P l (𝓝 π))
    {G : Set (X × Y)} (hg : IsOpen G) {b : ℝ}
    (hb : b < (π : Measure (X × Y)).real G) :
    ∀ᶠ i in l, b < (P i : Measure (X × Y)).real G := by
  rcases lt_or_ge b 0 with h|h
  · exact Eventually.of_forall fun _ => lt_of_lt_of_le h measureReal_nonneg
  have ht := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hl hg
  have hu := ((ENNReal.ofReal_lt_iff_lt_toReal h (measure_ne_top _ _)).mpr hb).trans_le ht
  exact (eventually_lt_of_lt_liminf hu).mono fun i hi =>
    (ENNReal.ofReal_lt_iff_lt_toReal h (measure_ne_top _ _)).mp hi

variable [CompactSpace X]

theorem mixed_eventually_gt (hl : Tendsto P l (𝓝 π))
    (he : ∀ᶠ i in l, Extends ν (P i)) {B : Set X} (hb : MeasurableSet B)
    {K : Set Y} (hk : IsOpen K) {b : ℝ}
    (h : b < (π : Measure (X × Y)).real (B ×ˢ K)) :
    ∀ᶠ i in l, b < (P i : Measure (X × Y)).real (B ×ˢ K) := by
  let ε := (π : Measure (X × Y)).real (B ×ˢ K) - b
  have hε : 0 < ε := sub_pos.mpr h
  obtain ⟨U, hs, hu, _, hg⟩ := hb.exists_isOpen_sdiff_lt
    (measure_ne_top (ν : Measure X) B) (ENNReal.ofReal_pos.mpr hε).ne'
  have hδ : (ν : Measure X).real (U \ B) < ε := by
    have h' := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hg
    rw [ENNReal.toReal_ofReal hε.le] at h'
    exact h'
  have hle := measureReal_mono (μ := (π : Measure (X × Y)))
    (Set.prod_mono hs (Subset.rfl (s := K)))
  have hu' : b + (ν : Measure X).real (U \ B) < (π : Measure (X × Y)).real (U ×ˢ K) := by
    unfold ε at hδ
    linarith
  filter_upwards [he, open_eventually_gt hl (hu.prod hk) hu'] with i hi hgt
  linarith [hi.error hb hu.measurableSet K]

theorem tendsto_mixed [l.NeBot] (hl : Tendsto P l (𝓝 π))
    (he : ∀ᶠ i in l, Extends ν (P i)) {B : Set X} (hb : MeasurableSet B)
    {K : Set Y} (hk : IsClopen K) :
    Tendsto (fun i => (P i : Measure (X × Y)).real (B ×ˢ K)) l
      (𝓝 ((π : Measure (X × Y)).real (B ×ˢ K))) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h => mixed_eventually_gt hl he hb hk.2 h, ?_⟩
  intro b h
  have h' : (ν : Measure X).real B - b < (π : Measure (X × Y)).real (B ×ˢ Kᶜ) := by
    linarith [(extends_limit hl he).split hb hk.2.measurableSet]
  filter_upwards [he, mixed_eventually_gt hl he hb hk.1.isOpen_compl h'] with i hi hgt
  linarith [hi.split hb hk.2.measurableSet]

/-- A forbidden mixed event remains null in the limit. -/
theorem null_limit [l.NeBot] (hl : Tendsto P l (𝓝 π))
    (he : ∀ᶠ i in l, Extends ν (P i)) {B : Set X} (hb : MeasurableSet B)
    {K : Set Y} (hk : IsOpen K)
    (hn : ∀ᶠ i in l, (P i : Measure (X × Y)) (B ×ˢ K) = 0) :
    (π : Measure (X × Y)) (B ×ˢ K) = 0 := by
  apply (measureReal_eq_zero_iff).mp
  by_contra e
  have hgt := mixed_eventually_gt hl he hb hk
    (lt_of_le_of_ne measureReal_nonneg (Ne.symm e))
  obtain ⟨i, hi, h⟩ := (hgt.and hn).exists
  exact hi.ne' ((measureReal_eq_zero_iff).mpr h)

end Weak

end Idempotent_Ultrafilters.Law
