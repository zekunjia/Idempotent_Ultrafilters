module

public import Idempotent_Ultrafilters.BlockCondensation
public import Idempotent_Ultrafilters.BlockTower

/-! # Deciding chains with explicit finite condensations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Blocks

open Set

/-- Countably many nested constraints have a common eventual condensation. -/
theorem condense_sequence {x : ℕ → ℕ → ℕ} (hb : ∀ i, Block (x i))
    (step : ∀ i, EventuallyCondenses (x (i+1)) (x i)) :
    ∃ y, Block y ∧ ∀ i, EventuallyCondenses y (x i) := by
  have down (i j : ℕ) (le : i ≤ j) : Refines (x j) (x i) := by
    induction le with
    | refl => exact .refl _
    | @step j _ ih => exact (step j).refines.trans ih
  obtain ⟨y,hy,_,r⟩ := refine_family hb
    (chain_directed fun i j lt => down i j lt.le) ∅
  exact ⟨y,hy,fun i => (refines_iff (hb i) hy).mp (r i)⟩

/-- A monochromatic condensation with no discarded initial terms. -/
theorem condense_color {x : ℕ → ℕ} (hx : Block x) (A : Set ℕ) :
    ∃ y, Condensation y x ∧ Block y ∧ (FS y 0 ⊆ A ∨ FS y 0 ⊆ Aᶜ) := by
  obtain ⟨z,hz,mono,d⟩ := refine_family (x := fun _ : Unit => x)
    (fun _ => hx) (fun _ _ => ⟨(),.refl _,.refl _⟩) A
  obtain ⟨m,hm⟩ := (refines_iff hx hz).mp (d ())
  have sub : FS (Stream'.drop m z) 0 ⊆ FS z 0 := by
    rw [FS_drop]
    exact tail_mono _ (Nat.zero_le _)
  exact ⟨_,hm,hm.block hx,mono.imp (sub.trans ·) (sub.trans ·)⟩

variable {ι : Type} [LinearOrder ι]

theorem condense_tower (hw : WellFounded ((· < ·) : ι → ι → Prop))
    (hc : ∀ i : ι, Countable (Iio i)) (A : ι → Set ℕ) :
    ∃ x : ι → ℕ → ℕ, (∀ i, Block (x i)) ∧
      (∀ i, FS (x i) 0 ⊆ A i ∨ FS (x i) 0 ⊆ (A i)ᶜ) ∧
      ∀ i j, i < j → EventuallyCondenses (x j) (x i) := by
  obtain ⟨x,hb,mono,down⟩ := tower hw hc A
  exact ⟨x,hb,mono,fun i j lt => (refines_iff (hb i) (hb j)).mp (down i j lt)⟩

theorem of_condensing_family (A : ι → Set ℕ) (he : Function.Surjective A)
    {x : ι → ℕ → ℕ} (hb : ∀ i, Block (x i))
    (hs : ∀ i, FS (x i) 0 ⊆ A i ∨ FS (x i) 0 ⊆ (A i)ᶜ)
    (hr : ∀ i j, i < j → EventuallyCondenses (x j) (x i)) :
    ∃ U : Ultrafilter ℕ, Free U ∧ Idempotent U ∧ HasBasis U ∧
      (∀ B : Set ℕ, B ∈ U ↔ ∃ i k, FS (x i) k ⊆ B) ∧
      ∀ i, A i ∈ U ↔ FS (x i) 0 ⊆ A i :=
  of_deciding_family A he hb hs (fun i j lt => (hr i j lt).refines)

end Idempotent_Ultrafilters.Blocks
