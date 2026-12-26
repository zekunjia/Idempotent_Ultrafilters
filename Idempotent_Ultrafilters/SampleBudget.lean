module

public import Idempotent_Ultrafilters.CompactLaw
public import Idempotent_Ultrafilters.UniverseDiagonal
public import Idempotent_Ultrafilters.UniverseBinary
public import Idempotent_Ultrafilters.RawAlignment
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A summable budget for truncating countably many covers

No independence is needed. For internal cutoffs it suffices to code
which finite rows meet their budgets, without coding the entire measure.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.SampleBudget

open ForcingName MeasureTheory Set
open scoped ENNReal

variable {W : Set V} {Λ : Type*} [MeasurableSpace Λ]

def Affordable (ν : Measure Λ) (E : ℕ → ℕ → Set Λ) (i n : ℕ) : Prop :=
  ν (⋃ j < n, E i j)ᶜ < 1 / 2 ^ (i + 3)

variable {ν : Measure Λ} [IsProbabilityMeasure ν] {E : ℕ → ℕ → Set Λ}

theorem cutoffs (hm : ∀ i j, MeasurableSet (E i j)) (hc : ∀ i, ∀ᵐ s ∂ν, ∃ j, s ∈ E i j) :
    ∃ k : ℕ → ℕ, ∀ i, Affordable ν E i (k i) := by
  apply Classical.axiomOfChoice
  intro i
  have zero : ν (⋂ j, (E i j)ᶜ) = 0 := by
    rw [← compl_iUnion]
    have full : ∀ᵐ s ∂ν, s ∈ ⋃ j, E i j := by simpa only [mem_iUnion] using hc i
    exact ae_iff.mp full
  have small : ν (⋂ j, (E i j)ᶜ) < 1 / 2 ^ (i+3) := by
    rw [zero]
    exact ENNReal.div_pos one_ne_zero (ENNReal.pow_ne_top (by norm_num))
  rw [measure_iInter_eq_iInf_measure_iInter_le
    (fun j => (hm i j).compl.nullMeasurableSet) ⟨0,measure_ne_top ν _⟩] at small
  obtain ⟨n,hn⟩ := iInf_lt_iff.mp small
  refine ⟨n+1,?_⟩
  simpa only [Affordable,compl_iUnion,Nat.lt_succ_iff] using hn

theorem internal (h : TransitiveZF W) (hm : ∀ i j, MeasurableSet (E i j))
    (hc : ∀ i, ∀ᵐ s ∂ν, ∃ j, s ∈ E i j) (hd : Diagonal.BinaryTest W (Affordable ν E)) :
    ∃ k : ℕ → ℕ, MapCode W k ∧ ∀ i, Affordable ν E i (k i) := by
  obtain ⟨u,hu⟩ := cutoffs hm hc
  have total (i : ℕ) : ∃ n, Affordable ν E i n := ⟨u i,hu i⟩
  have ht : Unary W (Diagonal.pick total) := fun hi => Diagonal.least h hd total hi
  exact ⟨_,ht.graph_mem h,Diagonal.pick_spec total⟩

theorem mass (hm : ∀ i j, MeasurableSet (E i j)) {k : ℕ → ℕ}
    (hk : ∀ i, Affordable ν E i (k i)) :
    3 / 4 ≤ ν.real (⋂ i, ⋃ j < k i, E i j) := by
  let U := ⋂ i, ⋃ j < k i, E i j
  have mu : MeasurableSet U := MeasurableSet.iInter fun i =>
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hm i j
  have le : ν Uᶜ ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ 3 := by
    unfold U
    rw [compl_iInter]
    calc
      _ ≤ ∑' i, ν (⋃ j < k i, E i j)ᶜ := measure_iUnion_le _
      _ ≤ ∑' i : ℕ, 1 / (2 : ℝ≥0∞) ^ (i + 3) := tsum_le_tsum fun i => (hk i).le
      _ = _ := by
        simp_rw [one_div,ENNReal.inv_pow,pow_add,ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two]
  have bound : ν.real Uᶜ ≤ 1 / 4 := by
    rw [measureReal_def]
    refine (ENNReal.toReal_mono (by finiteness) le).trans ?_
    norm_num [ENNReal.toReal_mul,ENNReal.toReal_pow]
  rw [probReal_compl_eq_one_sub mu] at bound
  change 3 / 4 ≤ ν.real U
  linarith

end Idempotent_Ultrafilters.Universe.SampleBudget
