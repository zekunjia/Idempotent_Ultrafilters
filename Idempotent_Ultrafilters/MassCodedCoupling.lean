module

public import Idempotent_Ultrafilters.MassTripleCode
public import Idempotent_Ultrafilters.MassCircuitListing
public import Idempotent_Ultrafilters.RawFullChoice

/-! # Internal, symmetric and recurrent couplings for outer sequences of ground tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Words Law Law.Orbit Filter
open scoped Topology Classical symmDiff

variable {N W : Set V} {v : Mixed.Family} {R X A : Set ℕ}
  (d : System N W v R) (c : Word ≃ ℕ) (s : ℕ → Member d.B)

set_option synthInstance.maxSize 512


open Collapse
open Idempotent_Ultrafilters.Universe.Dyadic

variable {M D : Set V} {K : V} {G : Set (P K)}
  {e : InaccessibleCut M D K} {h : TransitiveZF M}
  (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)

include hc hg in
theorem System.coded_of_consistent (m : Intermediate e h G N)
    (r : BranchReflection N v R) (free : Mixed.FreeOn (reals N) v)
    (d : System N ((site h e.height).ext G) v R) (s : ℕ → Member d.B)
    (ms : omegaGraph (fun i => (s i).val) ∈ (site h e.height).ext G)
    {C : Listing} (good : ∀ᵐ z ∂(d.law.map (sample c.toEmbedding s)).toMeasure,
      Consistent C z.2)
    (he : Interprets d.law c.toEmbedding s C.tests)
    (ha : A ∈ reals ((site h e.height).ext G)) (hx : X ∈ reals ((site h e.height).ext G))
    (sx : X ⊆ R) (xi : X.Infinite) :
    ∃ π : ProbabilityMeasure Triple,
      Coupling C (d.law.map (sample c.toEmbedding s)).toMeasure (c ⁻¹' A) π ∧
      Meets C (c ⁻¹' A) π X ∧
      code (π.map (tripleDigits c)) ∈ reals ((site h e.height).ext G) := by
  have hw := (site h e.height).generic_extension h hg
  have cw := (site h e.height).full_choice h hg.1 hw hc
  have inc := m.sub hg
  obtain ⟨P,b,u,mu,ok⟩ := reflect_checks e h hc hg r m inc free d.universe_mem
    d.labels_mem d.charge d.valid ms (fun i => (s i).property) ha hx sx xi
  obtain ⟨p,tr,ev,fit⟩ := shift_trace hw cw (inc (masks_mem d.model)) (inc b.inside)
    hx (Sample.MenuTable.mark_mem hw ms ha) mu ok
  obtain ⟨π,t,f,swap⟩ := d.translated_limit c s b ev fit
  rw [he.graph C.measurable_tests] at f
  obtain ⟨co,me⟩ := f.symmetric good swap
  exact ⟨_,co,me,d.triple_code c s _ hw inc ms tr ev t⟩

include hc hg in
theorem System.coded_coupling (m : Intermediate e h G N)
    (r : BranchReflection N v R) (free : Mixed.FreeOn (reals N) v)
    (d : System N ((site h e.height).ext G) v R) (s : ℕ → Member d.B)
    (ms : omegaGraph (fun i => (s i).val) ∈ (site h e.height).ext G)
    {C : Listing} (rep : ∀ i j, C.term i = C.term j → s i = s j)
    (he : Interprets d.law c.toEmbedding s C.tests)
    (ha : A ∈ reals ((site h e.height).ext G)) (hx : X ∈ reals ((site h e.height).ext G))
    (sx : X ⊆ R) (xi : X.Infinite) :
    ∃ π : ProbabilityMeasure Triple,
      Coupling C (d.law.map (sample c.toEmbedding s)).toMeasure (c ⁻¹' A) π ∧
      Meets C (c ⁻¹' A) π X ∧
      code (π.map (tripleDigits c)) ∈ reals ((site h e.height).ext G) := by
  have good : ∀ᵐ z ∂d.law.toMeasure.map (sample c.toEmbedding s), Consistent C z.2 := by
    have meas : MeasurableSet {z : Law.Sample | Consistent C z.2} := by
      simp only [Consistent,ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => measurableSet_eq_fun
          ((measurable_pi_apply i).comp measurable_snd)
          ((measurable_pi_apply j).comp measurable_snd)
    apply (ae_map_iff (sample_measurable _ _).aemeasurable meas).mpr
    exact Eventually.of_forall fun y i j eq =>
      congrArg (fun t => y (.inr (t,none))) (rep i j eq)
  exact System.coded_of_consistent c hc hg m r free d s ms good he ha hx sx xi

namespace Circuit

include hc hg in
/-- One coded marginal works for all shifts and all infinite subreservoirs.
Only the sequence of codes, not necessarily its range as an enumeration,
is required in the larger universe; each individual term is from the smaller one. -/
theorem Encoding.coded_couplings (m : Intermediate e h G N)
    (r : BranchReflection N v R) (free : Mixed.FreeOn (reals N) v)
    (d : System N ((site h e.height).ext G) v R) (E : Encoding) (C : Listing)
    (small : ∀ i, E.raw c.toEmbedding (C.term i) ∈ N)
    (outer : omegaGraph (fun i => E.raw c.toEmbedding (C.term i)) ∈ (site h e.height).ext G) :
    let W := (site h e.height).ext G
    let L := E.present c.toEmbedding C small outer
    let ν := L.marginal d
    ν.map Prod.fst = Law.fair ∧ Dyadic.code (ν.map (sampleDigits (weave c))) ∈ reals W ∧
    ∀ A ∈ reals W, ∀ X ∈ reals W, X ⊆ R → X.Infinite →
      ∃ π : ProbabilityMeasure Triple, Coupling C ν.toMeasure (c ⁻¹' A) π ∧
        Meets C (c ⁻¹' A) π X ∧ Dyadic.code (π.map (tripleDigits c)) ∈ reals W := by
  intro W L ν
  have hw := (site h e.height).generic_extension h hg
  have ms := L.labels_mem d hw (m.sub hg)
  exact ⟨L.fair d,d.marginal_code c (L.labels d) hw (m.sub hg) ms,
    fun _ ha _ hx sx xi => System.coded_coupling c hc hg m r free d (L.labels d) ms
      (L.coherent d) (L.interprets d) ha hx sx xi⟩

end Circuit

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
