module

public import Idempotent_Ultrafilters.LawExtraSymmetry

/-! # Finite demands on translated sample pairs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law.Orbit

open Set MeasureTheory Words
open scoped symmDiff

/-- All the first k tests agree on both sides at one common index of X
in the closed interval from k through n. -/
def Window (T : Tests) (X : Set ℕ) (k n : ℕ) (s t : Sample) : Prop :=
  ∃ m ≤ n, k ≤ m ∧ m ∈ X ∧ ∀ i < k,
    T i s m = s.2 i ∧ T i t m = t.2 i

/-- The translating mask and the coupling may change with the requested
prefix length. The cutoffs for earlier requests do not change. -/
def Feasible (T : Tests) (ν : ProbabilityMeasure Sample) (A : Mask) (X : Set ℕ)
    (c : Word ↪ ℕ) (u : ℕ → ℕ) :=
  ∀ n, ∃ g : Mask, (∀ i, c i < n → (i ∈ g ↔ i ∈ A)) ∧
    ∃ π : ProbabilityMeasure (Sample × Sample),
      π.val.map Prod.fst = ν.val ∧ π.val.map Prod.snd = ν.val ∧
      (∀ᵐ z ∂π.val, g = support z.1.1 ∆ support z.2.1) ∧
      ∀ k < n, 1 - 1 / ((k : ℝ) + 1) ≤ π.val.real {z | Window T X k (u k) z.1 z.2}

end Idempotent_Ultrafilters.Law.Orbit
