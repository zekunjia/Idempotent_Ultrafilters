module

public import Idempotent_Ultrafilters.MassBoundEvent
public import Idempotent_Ultrafilters.LawWindowRealizeBits

/-! # The marginal law under a change of internal shift -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set

open scoped Classical
variable {M : Set V} {H B : V} {w : V → ℝ} {v : Mixed.Family}

open MeasureTheory Filter
open scoped Topology

variable {μ : ProbabilityMeasure (Board M B)}

/-- A reading at one common ultrafilter limit on all finite observations.
The law itself is an ordinary countably additive probability. -/
def Reads (M : Set V) (H B : V) (w : V → ℝ) (μ : ProbabilityMeasure (Board M B)) :=
  ∀ A : Set (Board M B), IsClopen A →
    Tendsto (fun i => w (ZFSet.sep (fun x => board M H B i x ∈ A) (world M H)))
      (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 (μ.val.real A))

theorem side_measurable (g : Member (masks M)) : Measurable (side (B := B) g) :=
  Measurable.of_eval fun j => measurable_pi_apply (g,j)

theorem Reads.side_real (r : Reads M H B w μ)
    (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M) (sub : B ⊆ H)
    (good : Good M H (family v) B w) (g : Member (masks M))
    (A : Set (Sheet B)) (ha : IsClopen A) :
    Tendsto (fun i => w (ZFSet.sep (fun x => read M H B i x ∈ A) (world M H)))
      (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 ((μ.val.map (side g)).real A)) := by
  rw [measureReal_def,Measure.map_apply (side_measurable g) (Law.Cube.measurable ha)]
  refine (r _ (ha.preimage (side_continuous g))).congr' (Eventually.of_forall fun i => ?_)
  have b := (active_alg h mh mb).clopen _ (read_active h mh mb sub good i) A ha
  refine Eq.trans (congrArg w ?_) (good.1 _ g.property _ b)
  ext x
  simp only [ZFSet.mem_sep,mem_inverse,mem_preimage]
  exact and_congr_right fun hx => (and_iff_right (turn_into h mh g.property x hx)).symm

theorem Reads.same (r : Reads M H B w μ)
    (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M) (sub : B ⊆ H)
    (good : Good M H (family v) B w) (g a : Member (masks M)) :
    μ.map (side g) = μ.map (side a) := by
  apply Law.Cube.ext
  intro A ha
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact tendsto_nhds_unique (r.side_real h mh mb sub good g A ha)
    (r.side_real h mh mb sub good a A ha)

theorem Reads.lower (r : Reads M H B w μ)
    (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M) (sub : B ⊆ H)
    (hw : Charge M (world M H) w) (good : Good M H (family v) B w)
    (s : ℕ → Member B) (g : Member (masks M)) {k n : ℕ} {X : Set ℕ} {F U : V}
    (fin : FiniteV F) (inc : F ⊆ ZFSet.prod (masks M) B)
    (cover : ∀ j < k, ZFSet.pair ∅ (s j).val ∈ F ∧ ZFSet.pair g.val (s j).val ∈ F)
    (matchX : ∀ m ≤ n, nat m ∈ U ↔ m ∈ X)
    (bound : ∀ᶠ i in atTop, frac k k < w (trial M H F U k n i)) :
    frac k k ≤ μ.val.real (event s ⟨∅,empty_mask h⟩ g X k n) := by
  have a := active_alg h mh mb
  have e := event_clopen s ⟨∅,empty_mask h⟩ g X k n
  apply ge_of_tendsto (r _ e)
  filter_upwards [bound.filter_mono (Ultrafilter.of_le _)] with i hi
  have l := trial_active h mh mb sub good.2.1 fin inc U k n i
  have d := a.clopen _ (board_active h mh mb sub good i) _ e
  exact hi.le.trans (hw.mono h (h.transitive a.family l) (h.transitive a.family d)
    (trial_included h sub s g i cover matchX))

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
