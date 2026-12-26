module

public import Idempotent_Ultrafilters.ForcingNameLaws

/-!
# Single-step matching conditions for atomic forcing

When a child is enabled below a given condition, it remains enabled at
every strengthening. Thus requiring a match below every enabled condition
already yields the density of such matches, without another universal
quantifier. No separativity or countability assumptions are needed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.ForcingName.Name

universe u

variable {P : Type u} [Preorder P]

theorem forces_equal (x y : Name P) (p : P) :
    (equality x y).forces p ↔
      (∀ i, ∀ q ≤ p, q ≤ x.label i →
        ∃ r ≤ q, ∃ j, r ≤ y.label j ∧ (equality (x.sub i) (y.sub j)).forces r) ∧
      (∀ j, ∀ q ≤ p, q ≤ y.label j →
        ∃ r ≤ q, ∃ i, r ≤ x.label i ∧ (equality (x.sub i) (y.sub j)).forces r) := by
  rw [forces_equality]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨fun i q hq e => h i q hq e q le_rfl,
      fun j q hq e => k j q hq e q le_rfl⟩
  · rintro ⟨h,k⟩
    exact ⟨fun i _ hq e r hr => h i r (hr.trans hq) (hr.trans e),
      fun j _ hq e r hr => k j r (hr.trans hq) (hr.trans e)⟩

theorem forces_member (x y : Name P) (p : P) :
    (membership x y).forces p ↔
      ∀ q ≤ p, ∃ r ≤ q, ∃ j, r ≤ y.label j ∧ (equality x (y.sub j)).forces r :=
  forces_membership

end Idempotent_Ultrafilters.ForcingName.Name
