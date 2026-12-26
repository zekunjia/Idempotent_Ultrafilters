module

public import Idempotent_Ultrafilters.MassCircuitTruth

/-! # Uniform coupling from internal test programs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law.Orbit

set_option synthInstance.maxSize 512

variable {c : Word ↪ ℕ} {C : Listing}

namespace Presentation

variable (L : Presentation N W c C) (d : System N W v R)

noncomputable def marginal : ProbabilityMeasure Law.Sample := d.law.map (sample c (L.labels d))

theorem fair : (L.marginal d).map Prod.fst = Law.fair := by
  rw [marginal,Law.Cube.map_map _ measurable_fst (sample_measurable _ _)]
  exact d.fair c

/-- The same marginal works for every outer mask and every infinite
outer thinning of the reservoir. No semantic consistency with a chosen
measure, or access to an enumeration in the small model, is assumed. -/
theorem coupled (h : TransitiveZF W) (inc : N ⊆ W)
    {A X : Set ℕ} (ha : A ∈ reals W) (hx : X ∈ reals W) (sx : X ⊆ R) (xi : X.Infinite) :
    ∃ π : ProbabilityMeasure Triple,
      Coupling C (L.marginal d).toMeasure (c ⁻¹' A) π ∧ Meets C (c ⁻¹' A) π X :=
  d.uniform.triple (L.labels_mem d h inc) (L.coherent d) (L.interprets d) ha hx sx xi

end Presentation

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
