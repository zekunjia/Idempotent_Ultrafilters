module

public import Idempotent_Ultrafilters.LawAbsoluteMeasure
public import Idempotent_Ultrafilters.LawInternalWitnessBorel

/-! # Probability of a sample event presented by real codes

The real codes for an event and its complement are used in their
ambient interpretation. No additional regularity or external rank
parameter is part of the probability comparison.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.BorelCode

open Set MeasureTheory Law.Cube

variable {M : Set V} {A : Set Law.Sample}

theorem event (a : BorelCode M A) :
    ∃ c : Event (Words.Word ⊕ ℕ), ∀ {Ω : Type*} (X : Ω → Law.Sample),
      c.read (pack ∘ X) = X ⁻¹' A := by
  obtain ⟨c,h⟩ := Event.exists_code (unpack_measurable a.measurable)
  refine ⟨c,fun X => ?_⟩
  rw [← c.preimage,h]
  rfl

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω'}
    {X : Ω → Law.Sample} {Y : Ω' → Law.Sample}

theorem transfer (a : BorelCode M A)
    (h : Agree μ (pack ∘ X) ν (pack ∘ Y)) :
    μ.val (X ⁻¹' A) = ν.val (Y ⁻¹' A) :=
  h.measure (unpack_measurable a.measurable)

/-- Real codes in distinct models may define events independently.
A shared positive code suffices to identify their interpretations. -/
theorem same_positive {N : Set V} {B : Set Law.Sample}
    (a : BorelCode M A) {r : Set ℕ} (mr : r ∈ reals M) (nr : r ∈ reals N)
    (p : Projects r A) (q : Projects r B)
    (h : Agree μ (pack ∘ X) ν (pack ∘ Y)) :
    μ.val (X ⁻¹' A) = ν.val (Y ⁻¹' B) ∧ PositiveCode M B ∧ PositiveCode N A := by
  have e : A = B := Set.ext fun z => (p z).trans (q z).symm
  exact ⟨by rw [← e]; exact a.transfer h,⟨r,mr,q⟩,⟨r,nr,p⟩⟩

end Idempotent_Ultrafilters.Universe.Sample.BorelCode
