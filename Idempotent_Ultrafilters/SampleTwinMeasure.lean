module

public import Idempotent_Ultrafilters.SampleCardTwins
public import Idempotent_Ultrafilters.SampleGeneric

/-! # Generic twins obtained from a common probability space

The two event systems need not be independent. The exceptional set for
a return may depend on its finite set of labels and on its cutoff.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Card

open ForcingName MeasureTheory Set
open scoped symmDiff ENNReal

variable {B : Set V} {I : Type} [Preorder I] {S : Site B I}
  {N : SampleNames S} {z : V} {w : Mixed.Family} {A X : Set ℕ}
  {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} {E E' : I → Set Λ}

/-- Finite simultaneous correctness at a single position. -/
def success (N : SampleNames S) (E E' : I → Set Λ) (F : Finset V) (t : Λ) (m : ℕ) :=
  ∀ a ∈ F, correct N {p | t ∈ E p} a m ∧ correct N {p | t ∈ E' p} a m

structure PairLaw (N : SampleNames S) (z : V) (X A : Set ℕ)
    (μ : Measure Λ) (E E' : I → Set Λ) : Prop where
  left : S.FullWeights μ E
  right : S.FullWeights μ E'
  mask : ∀ᵐ t ∂μ, A = N.row {p | t ∈ E p} z ∆ N.row {p | t ∈ E' p} z
  recur : ∀ F : Finset V, (∀ a ∈ F, a ∈ N.labels) → ∀ k : ℕ,
    ∀ᵐ t ∂μ, ∃ m ≥ k, m ∈ X ∧ success N E E' F t m

/-- Arbitrarily small error for a bounded wait suffices. No uniform waiting
time across different finite families or starting positions is required. -/
theorem PairLaw.of_finite (left : S.FullWeights μ E) (right : S.FullWeights μ E')
    (mask : ∀ i : ℕ, ∀ᵐ t ∂μ,
      i ∈ A ↔ i ∈ N.row {p | t ∈ E p} z ∆ N.row {p | t ∈ E' p} z)
    (recur : ∀ F : Finset V, (∀ a ∈ F, a ∈ N.labels) → ∀ k : ℕ, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ b : ℕ, μ {t | ¬ ∃ m ≥ k, m < b ∧ m ∈ X ∧ success N E E' F t m} < ε) :
    PairLaw N z X A μ E E' := by
  refine ⟨left,right,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr mask] with t ht using Set.ext ht
  · intro F hf k
    rw [ae_iff]
    by_contra e
    obtain ⟨b,hb⟩ := recur F hf k _ (pos_iff_ne_zero.mpr e)
    apply hb.not_ge
    apply measure_mono
    rintro t hn ⟨m,hm,_,mx,ok⟩
    exact hn ⟨m,hm,mx,ok⟩

/-- Almost every sample gives a single pair meeting all finite return
requirements simultaneously. Countability is needed only externally. -/
theorem PairLaw.ae [IsProbabilityMeasure μ] (law : PairLaw N z X A μ E E')
    (h : TransitiveZF B) (hc : InternalChoice B) (hm : B.Countable) :
    ∀ᵐ t ∂μ, S.GroundGeneric {p | t ∈ E p} ∧ S.GroundGeneric {p | t ∈ E' p} ∧
      A = N.row {p | t ∈ E p} z ∆ N.row {p | t ∈ E' p} z ∧
      ∀ F : Finset V, (∀ a ∈ F, a ∈ N.labels) → ∀ k : ℕ,
        ∃ m ≥ k, m ∈ X ∧ success N E E' F t m := by
  let D := {F : Finset V | ∀ a ∈ F, a ∈ N.labels}
  have hd : D.Countable := by
    apply ((countable_ofPred_finite_subset hm).preimage Finset.coe_injective).mono
    exact fun F hf => ⟨F.finite_toSet,fun a ha => h.transitive N.labels_mem (hf a ha)⟩
  have all : ∀ᵐ t ∂μ, ∀ F ∈ D, ∀ k : ℕ, ∃ m ≥ k, m ∈ X ∧ success N E E' F t m :=
    (ae_ball_iff hd).mpr fun F hf => ae_all_iff.mpr (law.recur F hf)
  filter_upwards [law.left.generic h hc hm,law.right.generic h hc hm,law.mask,all]
    with t gt gt' eq ret using ⟨gt,gt',eq,ret⟩

/-- The law and event systems may be chosen separately for each pair of
ground tests; no common exceptional set across different laws is needed. -/
theorem twins_of_weights (Λ : Type*) [MeasurableSpace Λ] (h : TransitiveZF B)
    (hc : InternalChoice B) (hm : B.Countable)
    (laws : ∀ X ∈ w, ∀ A ∈ reals B, ∃ μ : Measure Λ, ∃ E E',
      IsProbabilityMeasure μ ∧ PairLaw N z X A μ E E') :
    Twins N z w := by
  intro X hx A ha
  obtain ⟨μ,E,E',pr,law⟩ := laws X hx A ha
  obtain ⟨t,gt,gt',eq,ret⟩ := (law.ae h hc hm).exists
  exact ⟨_,_,gt,gt',eq,ret⟩

end Idempotent_Ultrafilters.Universe.Sample.Card
