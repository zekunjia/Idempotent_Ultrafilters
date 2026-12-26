module

public import Idempotent_Ultrafilters.MassBoundPairs

/-! # A single marginal for all outer requests and their Borel readings -/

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

variable {W : Set V} {R : Set ℕ} {ρ : ProbabilityMeasure (Sheet B)}

/-- Only the label sequence needs to be in the outer world. Neither its
enumeration nor any test of existence of couplings has to be available
in the smaller model used to construct the charge. -/
def Simultaneous (W : Set V) (R : Set ℕ) (ρ : ProbabilityMeasure (Sheet B)) :=
  ∀ (c : Word ↪ ℕ) (s : ℕ → Member B), omegaGraph (fun i => (s i).val) ∈ W →
    ∀ A ∈ reals W, ∀ X ∈ reals W, X ⊆ R → X.Infinite →
    ∃ u, MapCode W u ∧ ∃ π, Fulfilled (ρ.map (scan c s)) (c ⁻¹' A) X u π

/-- The output bits in the common law give the prescribed Borel tests.
This condition speaks only about single samples, not their couplings. -/
def Interprets (ρ : ProbabilityMeasure (Sheet B)) (c : Word ↪ ℕ)
    (s : ℕ → Member B) (T : Law.Tests) :=
  ∀ᵐ y ∂ρ.toMeasure, ∀ i m, T i (sample c s y) m = y (.inr (s i,some m))

theorem Interprets.graph {T : Law.Tests} (r : Interprets ρ c s T)
    (ht : ∀ i m, Measurable fun z => T i z m) :
    ρ.map (scan c s) = (ρ.map (sample c s)).map (decorate T) := by
  rw [Law.Cube.map_map _ (measurable_decorate ht) (sample_measurable _ _)]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.map_congr
  filter_upwards [r] with y hy
  exact Prod.ext rfl (funext fun p => (hy p.1 p.2).symm)

theorem Simultaneous.triple (h : Simultaneous W R ρ) {C : Listing}
    (ms : omegaGraph (fun i => (s i).val) ∈ W)
    (rep : ∀ i j, C.term i = C.term j → s i = s j)
    (he : Interprets ρ c s C.tests)
    (ha : A ∈ reals W) (hx : X ∈ reals W) (sx : X ⊆ R) (xi : X.Infinite) :
    ∃ π : ProbabilityMeasure Triple,
      Coupling C (ρ.toMeasure.map (sample c s)) (c ⁻¹' A) π ∧ Meets C (c ⁻¹' A) π X := by
  obtain ⟨_,_,_,p⟩ := h c s ms A ha X hx sx xi
  rw [he.graph C.measurable_tests] at p
  have hc : ∀ᵐ z ∂ρ.toMeasure.map (sample c s), Consistent C z.2 := by
    have m : MeasurableSet {z : Law.Sample | Consistent C z.2} := by
      simp only [Consistent,ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => measurableSet_eq_fun
          ((measurable_pi_apply i).comp measurable_snd)
          ((measurable_pi_apply j).comp measurable_snd)
    apply (ae_map_iff (sample_measurable c s).aemeasurable m).mpr
    exact Eventually.of_forall fun y i j e =>
      congrArg (fun t => y (.inr (t,none))) (rep i j e)
  exact (exact_iff hc).mpr (p.coupled C.measurable_tests)

open Collapse

theorem Reads.simultaneous {N D : Set V} {K : V} {G : Set (P K)}
    (e : InaccessibleCut N D K) (h : TransitiveZF N)
    (hc : InternalChoice N) (hg : (site h e.height).GroundGeneric G)
    (r : BranchReflection M v R) (m : Intermediate e h G M)
    (inc : M ⊆ (site h e.height).ext G) (free : Mixed.FreeOn (reals M) v)
    (mh : H ∈ M) (mb : B ∈ M) (sub : B ⊆ H)
    (hw : Charge M (world M H) w) (good : Good M H (family v) B w)
    (d : Reads M H B w μ) :
    Simultaneous ((site h e.height).ext G) R (μ.map (side (origin m.zf))) := by
  intro c s ms A ha X hx sx xi
  obtain ⟨u,mu,p⟩ := FiniteSearch.reflect e h hc hg r m inc free mh mb hw good
    ms (fun i => (s i).property) ha hx sx xi
  exact ⟨u,mu,(d.partialPairs m.zf mh mb sub hw good (s := s) p).glue⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
