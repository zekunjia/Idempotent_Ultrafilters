module

public import Idempotent_Ultrafilters.MassSeedReturnWindow

/-! # Almost sure simultaneous recurrence implies exhaustion of internal trials -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter
open scoped Topology

variable {N : Set V} {H B : V} {w : V → ℝ} {v : Mixed.Family}
  {μ : ProbabilityMeasure (Board N B)}

/-- A recurrent finite panel succeeds with probability arbitrarily close to
one in a sufficiently long window, starting beyond any prescribed cutoff. -/
theorem boardWindow_large {E : Finset (Member (masks N) × Member B)} {U : Set ℕ}
    (recur : ∀ᵐ b ∂μ.toMeasure, {m ∈ U | ∀ p ∈ E, agrees p.2 m (side p.1 b)}.Infinite)
    (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ n, 1 - ε < μ.toMeasure.real (boardWindow E U k n) := by
  have mono : Monotone (boardWindow E U k) := by
    intro n j nj b hb
    obtain ⟨m,mn,rest⟩ := hb
    exact ⟨m,mn.trans nj,rest⟩
  have full : μ.toMeasure (⋃ n, boardWindow E U k n) = 1 := by
    rw [← measure_univ (μ := μ.toMeasure)]
    apply measure_congr
    filter_upwards [recur] with b hb
    obtain ⟨m,hm,gt⟩ := hb.exists_gt k
    have hit : b ∈ ⋃ n, boardWindow E U k n :=
      mem_iUnion.mpr ⟨m,m,le_rfl,gt.le,hm⟩
    exact iff_of_true hit (mem_univ _)
  have t := tendsto_measure_iUnion_atTop (μ := μ.toMeasure) mono
  have lim := (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp t
  rw [full,ENNReal.toReal_one] at lim
  exact (lim.eventually (lt_mem_nhds (sub_lt_self (1 : ℝ) he))).exists

/-- Recurrence may have a different exceptional null set for each finite
panel and each member of the family. No uniform bound on the windows is used. -/
theorem Reads.good_of_recurrence (r : Reads N H B w μ)
    (h : TransitiveZF N) (mh : H ∈ N) (mb : B ∈ N) (sub : B ⊆ H)
    (hw : Charge N (world N H) w) (iv : Invariant N H B w)
    (ready : ∀ t ∈ B, Ready N H B w t)
    (recur : ∀ U ∈ v, ∀ E : Finset (Member (masks N) × Member B),
      ∀ᵐ b ∂μ.toMeasure, {m ∈ U | ∀ p ∈ E, agrees p.2 m (side p.1 b)}.Infinite) :
    Good N H (family v) B w := by
  refine ⟨iv,ready,?_⟩
  intro F fin inc X hx k ε he
  obtain ⟨U,hu,rfl⟩ := mem_family_iff.mp hx
  obtain ⟨E,lim⟩ := r.trial_limit h mh mb sub hw iv ready fin inc
  obtain ⟨n,big⟩ := boardWindow_large (recur U hu E) k he
  exact ⟨n,(lim U k n).eventually (lt_mem_nhds big)⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
