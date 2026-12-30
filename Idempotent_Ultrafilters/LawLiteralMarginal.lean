module

public import Idempotent_Ultrafilters.LawLiteralChargeLaw
public import Idempotent_Ultrafilters.LawLiteralMain

/-! # Recovering the original sample distribution from the joint ground law -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace Circuit.LiteralCharge

variable (d : System N W v R) (f : ℕ → Position N)

noncomputable def observe (b : Coordinate N → Bool) : Law.Sample :=
  (fun i => b (.inl (numbers i)),fun j => b (denote (.inr (origin d.model,f j))))

theorem observe_measurable : Measurable (observe d f) :=
  (Measurable.of_eval fun i => measurable_pi_apply (.inl (numbers i) : Coordinate N)).prodMk
    (Measurable.of_eval fun j => measurable_pi_apply (denote (.inr (origin d.model,f j))))

theorem marginal (hm : N.Countable) (hv : univ ∈ v) :
    (law d).map (observe d f) =
      d.law.map (sample numbers.toEmbedding (Position.label d ∘ f)) := by
  rw [law,System.law,Law.Cube.map_map _ (observe_measurable d f) (evaluate_measurable d),
    Law.Cube.map_map _ (sample_measurable _ _) (side_measurable _)]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.map_congr
  filter_upwards [evaluate_eq d hm hv] with b hb
  exact Prod.ext rfl (funext fun j => hb (.inr (origin d.model,f j)))

end Circuit.LiteralCharge

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
