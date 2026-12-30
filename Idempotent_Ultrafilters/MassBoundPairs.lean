module

public import Idempotent_Ultrafilters.MassBoundRealize
public import Idempotent_Ultrafilters.MassBoundReflection
public import Idempotent_Ultrafilters.LawWindowLimit

/-! # Coupled readings of outer lists of possibly repeated ground labels -/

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

def sample (c : Word ↪ ℕ) (s : ℕ → Member B) (y : Sheet B) : Law.Sample :=
  (fun i => y (.inl (c i)),fun j => y (.inr (s j,none)))

def scan (c : Word ↪ ℕ) (s : ℕ → Member B) (y : Sheet B) : Decorated :=
  (sample c s y,fun p => y (.inr (s p.1,some p.2)))

def pairScan (c : Word ↪ ℕ) (s : ℕ → Member B) (a g : Member (masks M)) (b : Board M B) :=
  (scan c s (side a b),scan c s (side g b))

theorem sample_measurable (c : Word ↪ ℕ) (s : ℕ → Member B) :
    Measurable (sample c s) :=
  (Measurable.of_eval fun i => measurable_pi_apply (Sum.inl (c i))).prodMk
    (Measurable.of_eval fun j => measurable_pi_apply (Sum.inr (s j,none)))

theorem scan_measurable (c : Word ↪ ℕ) (s : ℕ → Member B) :
    Measurable (scan c s) :=
  (sample_measurable c s).prodMk (Measurable.of_eval fun p =>
    measurable_pi_apply (Sum.inr (s p.1,some p.2)))

theorem pair_measurable (c : Word ↪ ℕ) (s : ℕ → Member B) (a g : Member (masks M)) :
    Measurable (pairScan c s a g) :=
  ((scan_measurable c s).comp (side_measurable _)).prodMk
    ((scan_measurable c s).comp (side_measurable _))

theorem Reads.fixed_pair (r : Reads M H B w μ)
    (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M) (sub : B ⊆ H)
    (hw : Charge M (world M H) w) (good : Good M H (family v) B w)
    {l : ℕ} {J : Set ℕ} (hj : J ∈ reals M)
    (fit : (∀ i < l, i ∈ J ↔ i ∈ A) ∧
    ∀ k < l, ∃ F U : V, FiniteV F ∧ F ⊆ ZFSet.prod (masks M) B ∧
      (∀ j < k, ZFSet.pair ∅ (s j).val ∈ F ∧ ZFSet.pair (real J) (s j).val ∈ F) ∧
      (∀ m ≤ u k, nat m ∈ U ↔ m ∈ X) ∧
      ∀ᶠ i in atTop, frac k k < w (trial M H F U k (u k) i)) :
    let π := μ.map (pairScan c s (origin h) (shift hj))
    π.map Prod.fst = (μ.map (side (origin h))).map (scan c s) ∧
    π.map Prod.snd = (μ.map (side (origin h))).map (scan c s) ∧
    (∀ i, c i < l → ∀ᵐ z ∂π.toMeasure, z ∈ atMask (c ⁻¹' A) i) ∧
    ∀ k < l, 1 - 1 / ((k : ℝ) + 1) ≤ π.toMeasure.real (demand X k (u k)) := by
  obtain ⟨aeq,d⟩ := fit
  let f := pairScan c s (origin h) (shift hj)
  have mf := pair_measurable c s (origin h) (shift hj)
  refine ⟨?_,?_,fun i hi => ?_,fun k hk => ?_⟩
  · rw [Law.Cube.map_map μ measurable_fst mf,Law.Cube.map_map μ (scan_measurable _ _)
      (side_measurable _)]
    rfl
  · rw [Law.Cube.map_map μ measurable_snd mf,
      ← r.same h mh mb sub good (shift hj) (origin h),
      Law.Cube.map_map μ (scan_measurable _ _) (side_measurable _)]
    rfl
  · apply (ae_map_iff mf.aemeasurable (closed_atMask _ _).measurableSet).mpr
    filter_upwards [r.shifts h hw hj] with y ey
    change (side (origin h) y (.inl (c i)) ^^ side (shift hj) y (.inl (c i))) = bits (c ⁻¹' A) i
    have cancel (x z : Bool) : (x ^^ (x ^^ z)) = z := by cases x <;> cases z <;> rfl
    rw [ey, cancel]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,bits_true]
    exact aeq _ hi
  · obtain ⟨F,U,fin,inc,cov,em,bound⟩ := d k hk
    have b := r.lower h mh mb sub hw good s (shift hj) fin inc cov em bound
    rw [frac_diag] at b
    change _ ≤ (μ.val.map f).real (demand X k (u k))
    rw [measureReal_def,Measure.map_apply mf (closed_demand _ _ _).measurableSet]
    exact b

theorem Reads.partialPairs (r : Reads M H B w μ)
    (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M) (sub : B ⊆ H)
    (hw : Charge M (world M H) w) (good : Good M H (family v) B w)
    (p : Witness M H B w (fun i => (s i).val) A X u) :
    PartialPairs ((μ.map (side (origin h))).map (scan c s)) (c ⁻¹' A) X c u := by
  intro l
  obtain ⟨J,hj,aeq,d⟩ := p l
  exact ⟨_,r.fixed_pair h mh mb sub hw good hj ⟨aeq,d⟩⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
