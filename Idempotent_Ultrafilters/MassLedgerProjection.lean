module

public import Idempotent_Ultrafilters.MassLedgerListing

/-! # Exact projections to the unadorned seed and term answers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Indexing

variable (a : Indexing N B) (h : TransitiveZF N)
    {μ : ProbabilityMeasure (Signals N B)} {C : Listing} {s : ℕ → Member B}

def project (h : TransitiveZF N) (s : ℕ → Member B) (y : Signals N B) : Law.Sample :=
  (fun n => y (.inl (numbers n)),fun j => y (.inr (origin h,s j)))

theorem project_measurable : Measurable (project h s) :=
  (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
    (Measurable.of_eval fun _ => measurable_pi_apply _)

noncomputable def marginal (h : TransitiveZF N) (μ : ProbabilityMeasure (Signals N B))
    (s : ℕ → Member B) := μ.map (project h s)

theorem marginal_eq : (μ.map ((a.circuit h).observe (origin h))).map
    (sample numbers.toEmbedding s) = marginal h μ s := by
  rw [Law.Cube.map_map _ (sample_measurable _ _) (Syntax.observe_measurable _ _)]
  have p : sample numbers.toEmbedding s ∘ (a.circuit h).observe (origin h) = project h s := by
    funext y
    exact Prod.ext (funext fun i => Syntax.shifted_origin h y (numbers i)) rfl
  rw [p,marginal]

theorem consistent (e : ∀ i, C.term i = a.term (s i)) (coh : a.Coherent μ) :
    ∀ᵐ z ∂(marginal h μ s).toMeasure, Consistent C z.2 := by
  have meas : MeasurableSet {z : Law.Sample | Consistent C z.2} := by
    simp only [Consistent,ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_eq_fun
        ((measurable_pi_apply i).comp measurable_snd)
        ((measurable_pi_apply j).comp measurable_snd)
  apply (ae_map_iff (project_measurable h).aemeasurable meas).mpr
  filter_upwards [coh] with y hy
  exact fun i j u => hy _ _ _ ((e i).symm.trans (u.trans (e j)))

/-- A joint law indexed by terms gives coherent answers even if many
addresses have the same denotation. -/
abbrev TermSpace (N : Set V) :=
  (ℕ ⊕ Member (masks N) × ↥(System.LiteralTerms N)) → Bool

def denote (t : Member B) : ↥(System.LiteralTerms N) :=
  ⟨a.term t,a.literal h t⟩

def duplicate (x : TermSpace N) : Signals N B
  | .inl i => x (.inl i)
  | .inr (g,t) => x (.inr (g,a.denote h t))

theorem duplicate_measurable : Measurable (a.duplicate h) := by
  apply Measurable.of_eval
  rintro (i|⟨g,t⟩) <;> exact measurable_pi_apply _

theorem duplicate_coherent (hm : N.Countable) (mb : B ∈ N)
    (ρ : ProbabilityMeasure (TermSpace N)) : a.Coherent (ρ.map (a.duplicate h)) := by
  let _ := countable_member h hm mb
  let _ := countable_member h hm (masks_mem h)
  apply ae_all_iff.mpr
  intro g
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases e : a.term i = a.term j
  · have meas : MeasurableSet {y : Signals N B | y (.inr (g,i)) = y (.inr (g,j))} :=
      measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
    have f : a.denote h i = a.denote h j := Subtype.ext e
    refine ((ae_map_iff (a.duplicate_measurable h).aemeasurable meas).mpr
      (Eventually.of_forall fun y => ?_)).mono (fun _ p _ => p)
    simp only [duplicate,f]
  · exact Eventually.of_forall fun _ p => (e p).elim

end Indexing

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
