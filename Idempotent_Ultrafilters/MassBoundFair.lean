module

public import Idempotent_Ultrafilters.MassBoundDirect
public import Idempotent_Ultrafilters.LawWindowFair
public import Idempotent_Ultrafilters.UniverseTwoStep

/-! # Fairness of every injectively reindexed base of the common law -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set

open scoped Classical
variable {M : Set V} {H B : V} {w : V → ℝ} {v : Mixed.Family}

open MeasureTheory Filter
open scoped Topology

variable {μ : ProbabilityMeasure (Board M B)}

open Words Law.Orbit

variable {s : ℕ → Member B} {a g : Member (masks M)} {A X : Set ℕ} {c : Word ↪ ℕ}
  {u : ℕ → ℕ}

set_option synthInstance.maxSize 512

def baseBits (c : Word ↪ ℕ) (y : Sheet B) : Word → Bool :=
  fun j => y (.inl (c j))

theorem base_measurable (c : Word ↪ ℕ) : Measurable (baseBits (B := B) c) :=
  Measurable.of_eval fun j => measurable_pi_apply (Sum.inl (c j))

theorem Reads.fair (r : Reads M H B w μ)
    (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M) (sub : B ⊆ H)
    (hw : Charge M (world M H) w) (good : Good M H (family v) B w) (c : Word ↪ ℕ) :
    (μ.map (side (origin h))).map (baseBits c) = Law.fair := by
  apply Law.fair_of_finite_shifts
  intro f hf
  let J := c '' {i | f i = true}
  have hj : J ∈ reals M := Two.finite_real h (hf.image c)
  have eq (i : Word) : Decidable.decide (c i ∈ J) = f i := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    exact c.injective.mem_set_image
  have mf : Measurable fun x : Word → Bool => fun i => x i ^^ f i :=
    Measurable.of_eval fun i => (measurable_of_countable (fun b : Bool => b ^^ f i)).comp
      (measurable_pi_apply i)
  rw [Law.Cube.map_map _ mf (base_measurable _),
    Law.Cube.map_map _ (mf.comp (base_measurable _)) (side_measurable _)]
  refine Eq.trans ?_ (congrArg (fun ν : ProbabilityMeasure (Sheet B) => ν.map (baseBits c))
    (r.same h mh mb sub good (shift hj) (origin h)))
  rw [Law.Cube.map_map μ (base_measurable _) (side_measurable _)]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.map_congr
  filter_upwards [r.shifts h hw hj] with b hb
  funext i
  exact ((hb (c i)).trans (congrArg (fun t => side (origin h) b (.inl (c i)) ^^ t)
    (eq i))).symm

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
