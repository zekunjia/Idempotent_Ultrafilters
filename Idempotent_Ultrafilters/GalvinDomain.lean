module

public import Idempotent_Ultrafilters.MathiasSite
public import Idempotent_Ultrafilters.RelationAbsolute
public import Idempotent_Ultrafilters.RamseyDomain

/-! # Acceptance of finite patterns on a cone -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Galvin
open Set

def Accept (M : Set V) (F : Mixed.Family) (s A : Set ℕ) :=
  ∀ E ∈ reals M, E ⊆ A → E.Infinite → ∃ n : ℕ, s ∪ (E ∩ Iio n) ∈ F

def Reject (M : Set V) (F : Mixed.Family) (s A : Set ℕ) :=
  ∀ B ∈ reals M, B ⊆ A → B.Infinite → ¬ Accept M F s B

def Uniform (M : Set V) (F : Mixed.Family) (A : Set ℕ) :=
  ∀ s : Set ℕ, s.Finite → s ⊆ A → ∃ B ∈ reals M, B.Infinite ∧
    (Accept M F s B ∨ Reject M F s B) ∧ ∀ j ∈ A, (∀ i ∈ s, i < j) → j ∈ B

end Galvin

end Idempotent_Ultrafilters.Universe
