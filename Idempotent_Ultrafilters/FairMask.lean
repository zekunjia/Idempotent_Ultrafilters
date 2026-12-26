module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Independent fair bits and mask translation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law

open MeasureTheory Set
open scoped ENNReal

noncomputable def bitLaw : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

instance : IsProbabilityMeasure bitLaw := by
  constructor
  simp [bitLaw, ENNReal.inv_two_add_inv_two]

theorem fair_bit (b : Bool) : bitLaw {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [bitLaw]

theorem bitLaw_map (a : Bool) : bitLaw.map (fun x => x ^^ a) = bitLaw := by
  have h : Measurable (fun x => x ^^ a) := measurable_of_countable _
  unfold bitLaw
  rw [Measure.map_add _ _ h, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' h, Measure.map_dirac' h] <;> try exact h.aemeasurable
  cases a
  · rfl
  · exact add_comm _ _

variable {Z : Type*}

noncomputable def fair : ProbabilityMeasure (Z → Bool) :=
  ⟨Measure.infinitePi (fun _ => bitLaw),inferInstance⟩

theorem fair_invariant (a : Z → Bool) : fair.map (fun x i => x i ^^ a i) = fair := by
  apply Subtype.ext
  change (Measure.infinitePi (fun _ : Z => bitLaw)).map (fun x i => x i ^^ a i) = _
  rw [Measure.infinitePi_map_pi (f := fun i x => x ^^ a i) _ (fun _ => measurable_of_countable _)]
  simp only [bitLaw_map]
  rfl

theorem fair_marginal (i : Z) :
    (fair : ProbabilityMeasure (Z → Bool)).val.map (fun x => x i) = bitLaw :=
  Measure.infinitePi_map_eval (fun _ => bitLaw) i

end Idempotent_Ultrafilters.Law
