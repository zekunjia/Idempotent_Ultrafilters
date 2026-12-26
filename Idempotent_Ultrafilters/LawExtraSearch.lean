module

public import Idempotent_Ultrafilters.LawExtraReservoir
public import Idempotent_Ultrafilters.LawExtraSymmetry
public import Idempotent_Ultrafilters.ReservoirLaw

/-! # Simultaneous mask searches with the coupling chosen after the subreservoir -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law.Orbit

open Set Filter MeasureTheory Words
open Selective (Bits supp IsSelective)
open scoped Classical

variable {p : Ultrafilter ℕ} {μ : ProbabilityMeasure TablePoint}

def Solution (μ : ProbabilityMeasure TablePoint) (C : Listing) (A : Mask) (X : Set ℕ) :=
  ∃ π : ProbabilityMeasure Triple, Coupling C (μ.val.map C.observe) A π ∧ Meets C A π X

theorem solution_iff (C : Listing) (A : Mask) (X : Set ℕ) :
    Solution μ C A X ↔ Coupled (μ.val.map C.observe) (Paired C.tests A X) := by
  apply exact_iff
  have hm : MeasurableSet {s : Sample | Consistent C s.2} := by
    unfold Consistent
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => ?_
    exact measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply j).comp measurable_snd)
  exact (ae_map_iff C.measurable_observe.aemeasurable hm).mpr
    (Eventually.of_forall fun x => (observe_matching C ∅ x).1)

theorem large_solution (hi : ∀ a, μ.map (tableAction a) = μ)
    (hr : Recurs μ (p : Filter ℕ) tableTest) (C : Listing) (A : Mask)
    {X : Set ℕ} (hx : X ∈ p) : Solution μ C A X :=
  ⟨_,coupling C A hi,meets_of_recurs hr C A hx⟩

/-- A sufficient descriptive condition, without a restriction on the number
of masks or possible listings. The law of the triple may depend on all three
parameters, including the infinite subreservoir. -/
theorem analytic_extension (hp : IsSelective p)
    (hi : ∀ a, μ.map (tableAction a) = μ) (hr : Recurs μ (p : Filter ℕ) tableTest)
    (T : Set Listing) (ha : AnalyticSet {y : Bits |
      ¬ ∀ C ∈ T, ∀ A : Mask, Solution μ C A (supp y)}) {D : Set ℕ} (hd : D ∈ p) :
    ∃ H ∈ p, H ⊆ D ∧ ∀ X ⊆ H, X.Infinite → ∀ C ∈ T, ∀ A, Solution μ C A X :=
  hp.avoid_analytic ha (fun _ hx C _ A => large_solution hi hr C A hx) hd

section Certificates

variable {I : Type} [Countable I] (c : Word ↪ ℕ) (C : I → Listing)

/-- An exact failure description for a family of triple-law problems. -/
def Detects (μ : ProbabilityMeasure TablePoint) (K : I → Set Search.Triple) :=
  ∀ i, IsClosed (K i) ∧ ∀ b : Query,
    (¬ Solution μ (C i) (support b.1) (support b.2)) ↔ ∃ r, Search.Certificate c (K i) b r

omit [Countable I] in
theorem failure_trees (μ : ProbabilityMeasure TablePoint) :
    ∃ K, Detects c C μ K := by
  have step (i) : ∃ K, IsClosed K ∧ ∀ b : Query,
      (¬ Solution μ (C i) (support b.1) (support b.2)) ↔ ∃ r, Search.Certificate c K b r := by
    have : IsProbabilityMeasure (μ.val.map (C i).observe) := (μ.map (C i).observe).property
    obtain ⟨K,hK,e⟩ := Search.failure_tree (C i).measurable_tests
      (μ.val.map (C i).observe) c
    exact ⟨K,hK,fun b => (not_congr (solution_iff _ _ _)).trans (e b)⟩
  choose K h using step
  exact ⟨K,h⟩

theorem avoid_reports (hp : IsSelective p)
    (hi : ∀ a, μ.map (tableAction a) = μ) (hr : Recurs μ (p : Filter ℕ) tableTest)
    {K : I → Set Search.Triple} (hk : Detects c C μ K)
    (g : I → ℕ → Ordinal.{0}) {D : Set ℕ} (hd : D ∈ p) :
    ∃ H ∈ p, H ⊆ D ∧ ∀ X ⊆ H, X.Infinite →
      ¬ ∃ i l, Search.Report c (K i) (g i) (bits X,l) := by
  let _ : MetricSpace Bits := TopologicalSpace.metrizableSpaceMetric _
  have : PolishSpace Bits := by constructor
  apply hp.avoid_analytic _ _ hd
  · have h (y : Bits) : bits (supp y) = y := bits_support _
    simp only [h,not_not]
    rw [ofPred_exists]
    apply AnalyticSet.iUnion
    intro i
    obtain ⟨S,hs,eq⟩ := Search.reports_as_tree c (K i) (g i)
    have e : {y : Bits | ∃ l, Search.Report c (K i) (g i) (y,l)} = Prod.fst '' S := by
      ext y
      rw [mem_ofPred_eq,← eq]
      exact ⟨fun ⟨z,hz⟩ => ⟨(y,z),hz,rfl⟩,fun ⟨⟨_,z⟩,hz,rfl⟩ => ⟨z,hz⟩⟩
    rw [e]
    exact hs.analyticSet.image_of_continuous continuous_fst
  · rintro X hx ⟨i,⟨a,e⟩,r⟩
    exact ((hk i).2 (a,bits X)).mpr ⟨g i ∘ e,r⟩
      (large_solution hi hr _ _ (by simpa only [support_bits] using hx))

/-- One alphabet per listing suffices. No common rank bound is required
across different listings. The alphabets must work uniformly over masks and
subreservoirs for each fixed listing. -/
theorem bounded_extension (hp : IsSelective p)
    (hi : ∀ a, μ.map (tableAction a) = μ) (hr : Recurs μ (p : Filter ℕ) tableTest)
    {K : I → Set Search.Triple} (hk : Detects c C μ K)
    (g : I → ℕ → Ordinal.{0}) {D : Set ℕ} (hd : D ∈ p)
    (hb : ∀ i (b : Query), support b.2 ⊆ D → (support b.2).Infinite →
      (∃ r, Search.Certificate c (K i) b r) →
      ∃ u, Search.Certificate c (K i) b (g i ∘ u)) :
    ∃ H ∈ p, H ⊆ D ∧ ∀ X ⊆ H, X.Infinite → ∀ i A, Solution μ (C i) A X := by
  obtain ⟨H,hH,hs,e⟩ := avoid_reports c C hp hi hr hk g hd
  refine ⟨H,hH,hs,fun X hx hxi i A => ?_⟩
  by_contra hn
  have test := hb i (bits A,bits X)
  simp only [support_bits] at test
  have fail := ((hk i).2 (bits A,bits X)).mp
  simp only [support_bits] at fail
  obtain ⟨u,hu⟩ := test (hx.trans hs) hxi (fail hn)
  exact e X hx hxi ⟨i,⟨bits A,u⟩,hu⟩

end Certificates

end Idempotent_Ultrafilters.Law.Orbit
