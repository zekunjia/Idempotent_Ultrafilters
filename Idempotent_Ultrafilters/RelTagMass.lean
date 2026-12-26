module

public import Idempotent_Ultrafilters.RelTagHalf

/-! # A lower bound from two approximations whose negative cores meet in a null set -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile.Tag

open ForcingName Set

open Words Law MeasureTheory Filter
open scoped Classical
variable {M : Set V} {A R Y : Set ℕ} {s t : Sample} (f : ℕ → ℕ)

theorem large {ν : Measure Sample} [IsProbabilityMeasure ν]
    {P Q U V : Set Sample} (mq : MeasurableSet Q)
    (mv : MeasurableSet V)
    (hp : 1 - 1 / 4 < ν.real (U ∪ P)) (hq : 1 - 1 / 4 < ν.real (V ∪ Q))
    (hz : ν (U ∩ V) = 0) : 1 / 2 < ν.real (P ∪ Q) := by
  have a := measureReal_union_add_inter (μ := ν) (s := U ∪ P) (mv.union mq)
  have b := measureReal_mono (μ := ν) (subset_univ ((U ∪ P) ∪ (V ∪ Q)))
  rw [probReal_univ] at b
  have incl : (U ∪ P) ∩ (V ∪ Q) ⊆ (P ∪ Q) ∪ (U ∩ V) := by
    rintro x ⟨u|p,v|q⟩
    · exact .inr ⟨u,v⟩
    · exact .inl (.inr q)
    · exact .inl (.inl p)
    · exact .inl (.inl p)
  have c := (measureReal_mono (μ := ν) incl).trans (measureReal_union_le _ _)
  have z : ν.real (U ∩ V) = 0 := by simp [measureReal_def,hz]
  rw [z,add_zero] at c
  linarith

end Idempotent_Ultrafilters.Universe.Rel.Profile.Tag
