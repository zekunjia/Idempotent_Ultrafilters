module

public import Idempotent_Ultrafilters.SecondBridgeTowers

/-! # Exact standard meaning of the two separate-list tower sentences -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Internal.Jump Oracle
open PRCode (standard)

variable (D : Set (Set ℕ))

theorem zero_standard (B : Set ℕ) (e : ℕ) :
    transition (System.onNaturals D) standard atZero B e ↔ Lists.stops (· ∈ B) e 0 := by
  refine Iff.trans ?_ (search_std D B e 0)
  exact (show transition (System.onNaturals D) standard atZero B e ↔
    (System.onNaturals D).oracle B Verification.step (standard.binary toDiag e 0) by
      unfold transition
      erw [zero_route (S := System.onNaturals D) (M := standard)]
      rfl).trans ((natural_sound D).reverse B e (0 : ℕ)).symm

theorem pair_standard (B : Set ℕ) (z : ℕ) :
    transition (System.onNaturals D) standard atPair B z ↔
      Lists.stops (· ∈ B) z.unpair.2 z.unpair.1 := by
  refine Iff.trans ?_ (search_std D B _ _)
  exact (show transition (System.onNaturals D) standard atPair B z ↔
    (System.onNaturals D).oracle B Verification.step
      (standard.binary toDiag z.unpair.2 z.unpair.1) by
      unfold transition
      erw [pair_route (S := System.onNaturals D) (M := standard)]
      erw [PRCode.std_left,PRCode.std_right]
      rfl).trans ((natural_sound D).reverse B _ _).symm

theorem zero_omega_nat :
    atZeroOmega.holds (System.onNaturals D) [] [] ↔
      ∀ B ∈ D, ∃ T ∈ D, (∀ z, Nat.pair 0 z ∈ T ↔ z ∈ B) ∧
        ∀ r z, Nat.pair (r+1) z ∈ T ↔ Lists.stops (fun i => Nat.pair r i ∈ T) z 0 := by
  simp only [atZeroOmega,Form.holds_setAll,Form.holds,
    holds_columns _ (zero_step (natural_sound D)),Columns]
  exact forall_congr' fun B => imp_congr Iff.rfl (exists_congr fun T =>
    and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun r => forall_congr' fun z =>
      iff_congr Iff.rfl (zero_standard D {i | Nat.pair r i ∈ T} z))))

theorem pair_omega_nat :
    atPairOmega.holds (System.onNaturals D) [] [] ↔
      ∀ B ∈ D, ∃ T ∈ D, (∀ z, Nat.pair 0 z ∈ T ↔ z ∈ B) ∧
        ∀ r z, Nat.pair (r+1) z ∈ T ↔
          Lists.stops (fun i => Nat.pair r i ∈ T) z.unpair.2 z.unpair.1 := by
  simp only [atPairOmega,Form.holds_setAll,Form.holds,
    holds_columns _ (pair_step (natural_sound D)),Columns]
  exact forall_congr' fun B => imp_congr Iff.rfl (exists_congr fun T =>
    and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun r => forall_congr' fun z =>
      iff_congr Iff.rfl (pair_standard D {i | Nat.pair r i ∈ T} z))))

end Idempotent_Ultrafilters.Higher.Second.Bridge
