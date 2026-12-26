module

public import Idempotent_Ultrafilters.MassBoundLaw

/-! # The coordinatewise shift constraints persist at the limit -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set

open scoped Classical
variable {M : Set V} {H B : V} {w : V → ℝ} {v : Mixed.Family}

open MeasureTheory Filter
open scoped Topology

variable {μ : ProbabilityMeasure (Board M B)}

def origin (h : TransitiveZF M) : Member (masks M) := ⟨∅,empty_mask h⟩

noncomputable def shift {J : Set ℕ} (h : J ∈ reals M) : Member (masks M) :=
  ⟨real J,mem_masks.mpr ⟨h,real_subset_omega J⟩⟩

theorem Reads.certain (r : Reads M H B w μ)
    (h : TransitiveZF M) (hw : Charge M (world M H) w)
    {A : Set (Board M B)} (ha : IsClopen A)
    (p : ∀ i, ∀ x ∈ world M H, board M H B i x ∈ A) : ∀ᵐ b ∂μ.val, b ∈ A := by
  have eq (i : ℕ) : ZFSet.sep (fun x => board M H B i x ∈ Aᶜ) (world M H) = ∅ := by
    ext x
    rw [ZFSet.mem_sep]
    exact iff_of_false (fun z => z.2 (p i x z.1)) (ZFSet.notMem_empty x)
  have d := r _ ha.compl
  simp only [eq,hw.empty h] at d
  exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top μ.toMeasure _)).mp (tendsto_nhds_unique d tendsto_const_nhds))

theorem Reads.shifts (r : Reads M H B w μ)
    (h : TransitiveZF M) (hw : Charge M (world M H) w)
    {J : Set ℕ} (hj : J ∈ reals M) :
    ∀ᵐ b ∂μ.val, ∀ i : ℕ, side (shift hj) b (.inl i) =
      (side (origin h) b (.inl i) ^^ Decidable.decide (i ∈ J)) := by
  apply ae_all_iff.mpr
  intro i
  have hc : Continuous fun b : Board M B =>
      (side (shift hj) b (.inl i),side (origin h) b (.inl i)) :=
    (continuous_apply _).prodMk (continuous_apply _)
  apply r.certain h hw ((isClopen_discrete {p : Bool × Bool |
    p.1 = (p.2 ^^ Decidable.decide (i ∈ J))}).preimage hc)
  intro n x hx
  change read M H B n (turn M H (real J) x) (.inl i) =
    (read M H B n (turn M H ∅ x) (.inl i) ^^ Decidable.decide (i ∈ J))
  rw [turn_empty hx]
  by_cases a : i ∈ J <;> by_cases d : nat i ∈ x <;>
    simp [read,nat_turn,mem_symm,mem_real,a,d]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
