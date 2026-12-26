module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Tactic.Linarith

/-!
# Large compact cores and simultaneous samples from probability couplings

Two marginals equal to the original law suffice; independence is not
required. The relation imposed on the pair needs only to hold almost
everywhere for the coupling. A fixed pair of compact cores works for
all the couplings in a family, even one indexed by an uncountable set.
-/

@[expose] public section

open MeasureTheory Set

namespace Idempotent_Ultrafilters.Law

variable {Λ : Type*} [MeasurableSpace Λ]
variable {ν : Measure Λ}

/-- A joint probability law with both marginals ν, concentrated on the
specified relation. The relation itself need not be Borel. -/
def Coupled (ν : Measure Λ) (r : Λ → Λ → Prop) : Prop :=
  ∃ π : Measure (Λ × Λ), IsProbabilityMeasure π ∧
    π.map Prod.fst = ν ∧ π.map Prod.snd = ν ∧ ∀ᵐ z ∂π, r z.1 z.2

theorem joint_lower_bound {π : Measure (Λ × Λ)} [IsProbabilityMeasure π]
    (hf : π.map Prod.fst = ν) (hs : π.map Prod.snd = ν)
    {K L : Set Λ} (hK : MeasurableSet K) (hL : MeasurableSet L) :
    ν.real K + ν.real L - 1 ≤ π.real (Prod.fst ⁻¹' K ∩ Prod.snd ⁻¹' L) := by
  have e₁ : π.real (Prod.fst ⁻¹' K) = ν.real K := by
    rw [measureReal_def, ← Measure.map_apply measurable_fst hK, hf]
    rfl
  have e₂ : π.real (Prod.snd ⁻¹' L) = ν.real L := by
    rw [measureReal_def, ← Measure.map_apply measurable_snd hL, hs]
    rfl
  have he := measureReal_union_add_inter (μ := π) (s := Prod.fst ⁻¹' K)
    (measurable_snd hL)
  have hle := measureReal_mono (μ := π)
    (subset_univ (Prod.fst ⁻¹' K ∪ Prod.snd ⁻¹' L))
  rw [probReal_univ] at hle
  rw [e₁, e₂] at he
  linarith

theorem Coupled.samples {r : Λ → Λ → Prop} (h : Coupled ν r)
    {K L : Set Λ} (hK : MeasurableSet K) (hL : MeasurableSet L)
    (hlarge : 1 < ν.real K + ν.real L) :
    ∃ s ∈ K, ∃ t ∈ L, r s t := by
  obtain ⟨π, hπ, hf, hs, hr⟩ := h
  have hp : 0 < π.real (Prod.fst ⁻¹' K ∩ Prod.snd ⁻¹' L) :=
    lt_of_lt_of_le (sub_pos.mpr hlarge) (joint_lower_bound hf hs hK hL)
  by_contra hn
  have sub : Prod.fst ⁻¹' K ∩ Prod.snd ⁻¹' L ⊆ {z : Λ × Λ | ¬ r z.1 z.2} :=
    fun z hz h => hn ⟨z.1,hz.1,z.2,hz.2,h⟩
  have e := measure_mono_null sub (ae_iff.mp hr)
  exact hp.ne' ((measureReal_eq_zero_iff).mpr e)

theorem Coupled.same_set {r : Λ → Λ → Prop} (h : Coupled ν r)
    {K : Set Λ} (hK : MeasurableSet K) (hlarge : 1 / 2 < ν.real K) :
    ∃ s ∈ K, ∃ t ∈ K, r s t :=
  h.samples hK hK (by linarith)

section Compact

variable [MetricSpace Λ] [CompactSpace Λ] [BorelSpace Λ] [IsProbabilityMeasure ν]

theorem compact_inside {C : Set Λ} (hC : NullMeasurableSet C ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K ⊆ C, IsCompact K ∧ ν.real C < ν.real K + ε := by
  obtain ⟨S, hs, hm, he⟩ := hC.exists_measurable_subset_ae_eq
  obtain ⟨K, hk, hc, h⟩ := hm.exists_isCompact_lt_add
    (measure_ne_top ν S) (ENNReal.ofReal_pos.mpr hε).ne'
  refine ⟨K, hk.trans hs, hc, ?_⟩
  rw [← measureReal_congr he]
  have g := (ENNReal.toReal_lt_toReal (measure_ne_top ν S)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν K, ENNReal.ofReal_ne_top⟩)).mpr h
  rw [ENNReal.toReal_add (measure_ne_top ν K) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at g
  exact g

theorem compact_partition {C : Bool → Set Λ}
    (hC : ∀ b, NullMeasurableSet (C b) ν) (hd : Disjoint (C false) (C true))
    (hfull : ∀ᵐ s ∂ν, s ∈ C false ∪ C true) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Bool → Set Λ, (∀ b, IsCompact (K b) ∧ K b ⊆ C b) ∧
      Disjoint (K false) (K true) ∧ 1 - ε < ν.real (K false ∪ K true) := by
  choose K hs hc hk using fun b => compact_inside (hC b) (half_pos hε)
  have d := hd.mono (hs false) (hs true)
  refine ⟨K, fun b => ⟨hc b,hs b⟩, d, ?_⟩
  have e : C false ∪ C true =ᵐ[ν] univ := ae_eq_univ.mpr (ae_iff.mp hfull)
  have u := measureReal_union_le (μ := ν) (C false) (C true)
  rw [measureReal_congr e, probReal_univ] at u
  rw [measureReal_union d (hc true).measurableSet]
  linarith [hk false,hk true]

/-- A two-sided approximation for a single set in the completion. -/
theorem compact_complement {C : Set Λ} (hC : NullMeasurableSet C ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K ⊆ C, ∃ L ⊆ Cᶜ, IsCompact K ∧ IsCompact L ∧
      1 - ε < ν.real K + ν.real L := by
  obtain ⟨K, hk, hc, hu⟩ := compact_inside hC (half_pos hε)
  obtain ⟨L, hl, hd, hv⟩ := compact_inside hC.compl (half_pos hε)
  refine ⟨K, hk, L, hl, hc, hd, ?_⟩
  rw [probReal_compl_eq_one_sub₀ hC] at hv
  linarith

/-- Almost every first coordinate has a witness. Approximation before
projection avoids any measurability assumption on the projected relation. -/
theorem Coupled.ae_witness {r : Λ → Λ → Prop} (h : Coupled ν r) :
    ∀ᵐ s ∂ν, ∃ t, r s t := by
  obtain ⟨π,hπ,hf,_,hr⟩ := h
  let G := {z : Λ × Λ | r z.1 z.2}
  let B := {s : Λ | ¬ ∃ t, r s t}
  have e : G =ᵐ[π] univ := ae_eq_univ.mpr (ae_iff.mp hr)
  have hg : NullMeasurableSet G π := nullMeasurableSet_univ.congr e.symm
  rw [ae_iff]
  change ν B = 0
  apply (measureReal_eq_zero_iff).mp
  by_contra hn
  have hp : 0 < ν.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  obtain ⟨K, hs, hc, hu⟩ := compact_inside hg hp
  let P := Prod.fst '' K
  have hm : MeasurableSet P := (hc.image continuous_fst).measurableSet
  have hle : π.real K ≤ ν.real P := by
    have g := measureReal_mono (μ := π) (subset_preimage_image Prod.fst K)
    rw [measureReal_def (s := Prod.fst ⁻¹' (Prod.fst '' K)),
      ← Measure.map_apply measurable_fst hm, hf] at g
    exact g
  have hb : B ⊆ Pᶜ := by
    rintro _ h ⟨z,hz,rfl⟩
    exact h ⟨z.2,hs hz⟩
  have g := measureReal_mono (μ := ν) hb
  rw [probReal_compl_eq_one_sub hm] at g
  rw [measureReal_congr e, probReal_univ] at hu
  linarith

variable {Mask ι : Type*} {D : Set ι} {rel : Mask → Set ι → Λ → Λ → Prop}

/-- Select the two cores before the mask or infinite restriction is
specified. The witnessing samples may depend on both. -/
theorem uniform_samples {C : Bool → Set Λ}
    (hC : ∀ b, NullMeasurableSet (C b) ν) (hd : Disjoint (C false) (C true))
    (hfull : ∀ᵐ s ∂ν, s ∈ C false ∪ C true)
    (hc : ∀ a X, X ⊆ D → X.Infinite → Coupled ν (rel a X)) :
    ∃ K : Bool → Set Λ, (∀ b, IsCompact (K b) ∧ K b ⊆ C b) ∧
      Disjoint (K false) (K true) ∧ 1 / 2 < ν.real (K false ∪ K true) ∧
      ∀ a X, X ⊆ D → X.Infinite →
        ∃ s ∈ K false ∪ K true, ∃ t ∈ K false ∪ K true, rel a X s t := by
  obtain ⟨K,hk,d,h⟩ := compact_partition hC hd hfull (ε := 1 / 2) (by linarith)
  have ht : 1 / 2 < ν.real (K false ∪ K true) := by linarith
  exact ⟨K, hk, d, ht, fun a X hs hi => (hc a X hs hi).same_set
    (((hk false).1.union (hk true).1).measurableSet) ht⟩

omit [CompactSpace Λ] [IsProbabilityMeasure ν] in
/-- If a pair of compact cores cannot provide witnesses for every
index, its union has probability at most one half. -/
theorem compact_half {K : Bool → Set Λ} (hk : ∀ b, IsCompact (K b))
    (hc : ∀ a X, X ⊆ D → X.Infinite → Coupled ν (rel a X))
    (hn : ¬ ∀ a X, X ⊆ D → X.Infinite →
      ∃ s ∈ K false ∪ K true, ∃ t ∈ K false ∪ K true, rel a X s t) :
    ν.real (K false ∪ K true) ≤ 1 / 2 := by
  by_contra! hl
  exact hn fun a X hs hi => (hc a X hs hi).same_set
    ((hk false).union (hk true)).measurableSet hl

/-- The compact bound rules out a conull measurable partition. -/
theorem not_conull {C : Bool → Set Λ}
    (hC : ∀ b, NullMeasurableSet (C b) ν) (hd : Disjoint (C false) (C true))
    (hb : ∀ K : Bool → Set Λ, (∀ b, IsCompact (K b) ∧ K b ⊆ C b) →
      ν.real (K false ∪ K true) ≤ 1 / 2) :
    ¬ ∀ᵐ s ∂ν, s ∈ C false ∪ C true := by
  intro hfull
  obtain ⟨K,hk,_,h⟩ := compact_partition hC hd hfull (ε := 1 / 2) (by linarith)
  linarith [hb K hk]

end Compact

end Idempotent_Ultrafilters.Law
