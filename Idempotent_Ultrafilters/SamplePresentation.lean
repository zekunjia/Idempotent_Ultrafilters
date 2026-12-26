module

public import Idempotent_Ultrafilters.SampleBoardMass
public import Idempotent_Ultrafilters.SetFinite

/-! # Ground presentations of mask and agreement laws -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M N : Set V}

open Law MeasureTheory

/-- The finite comparisons required to use a site in the smaller universe.
Neither the measure itself nor an enumeration of the site has to live there. -/
def Sample.Charged (B : Set V) {I : Type} [Preorder I] (S : Site B I)
    (ν : Measure Law.Sample) (E : I → Set Law.Sample) : Prop :=
  ∃ L ∈ B, ∀ X ∈ B, X ⊆ S.carrier → FiniteV X → ∀ n : ℕ,
    ZFSet.pair X (nat n) ∈ L ↔ ν (⋃ p ∈ {p | S.code p ∈ X}, E p)ᶜ < 1 / 2 ^ (n+3)

/-- The mask and agreement matrix can be read simultaneously from a small site
with ground-coded finite charge comparisons. The listing need only be internal
to the upper universe, and the readings hold modulo null sets. -/
def Sample.Presented (D B W : Set V) (ν : Measure Law.Sample)
    (σ : ℕ → Words.Word) (F : Tests) : Prop :=
  ∃ I : Type, ∃ _ : Preorder I, Nonempty I ∧
  ∃ S : Site B I, (∃ C ∈ D, S.carrier ⊆ C) ∧
  ∃ t : SampleNames S, t.Complete ∧ ∃ z ∈ t.labels,
  ∃ ℓ : ℕ → V, omegaGraph ℓ ∈ W ∧ (∀ i, ℓ i ∈ t.labels) ∧
    (∀ x ∈ t.labels, ∃ i, ℓ i = x) ∧
  ∃ E : I → Set Law.Sample, S.FullWeights ν E ∧ Sample.Charged B S ν E ∧
    ∀ᵐ s ∂ν, let H := {p | s ∈ E p}
      σ ⁻¹' support s.1 = t.row H z ∧
      ∀ j m, Bases.cell j m ∈ agreement F s ↔
        (SampleNames.Hit S H t.yes (ℓ j) ↔ m ∈ t.row H (ℓ j))

end Idempotent_Ultrafilters.Universe
