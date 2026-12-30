module

public import Idempotent_Ultrafilters.MassLedgerNames
public import Idempotent_Ultrafilters.MassLedgerSelectorBase

/-! # Simultaneous recurrence of all finite tables of names -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Registry

variable {h₀ : TransitiveZF N} {hc₀ : InternalChoice N}
    {ν : ProbabilityMeasure (Signals N (carrier h₀))}

namespace Chart

variable (c : Chart h₀ hc₀ ν)

theorem return_match (r : (indexing h₀).Returns ν v) (hu : univ ∈ v)
    (u : ℕ → Member (carrier h₀)) (n : ℕ) :
    ∀ᵐ y ∂c.z.law.toMeasure, ∃ m ≥ n, ∀ i < n, (circuit h₀).test (origin h₀) (u i) m (c.z.raw y) =
      c.z.raw y (.inr (origin h₀,u i)) := by
  let A (y : Signals N (carrier h₀)) := ∃ m ≥ n, ∀ i < n, (circuit h₀).test (origin h₀) (u i) m y =
    y (.inr (origin h₀,u i))
  have a : MeasurableSet {y | A y} := by
    simp only [A,ofPred_exists,ofPred_and,ofPred_forall]
    exact MeasurableSet.iUnion fun m => (MeasurableSet.const _).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_eq_fun
      ((circuit h₀).test_measurable (origin h₀) (u i) m) (measurable_pi_apply _))
  have e : ∀ᵐ x ∂(c.z.law.map c.z.raw).toMeasure, A x := by
    rw [c.projected]
    apply (ae_map_iff (flatten_measurable h₀).aemeasurable a).mpr
    have recurs : (circuit h₀).Recurs ν v := (indexing h₀).recurs h₀ r
    filter_upwards [recurs univ hu ((Finset.range n).image fun i => (origin h₀,u i))] with y hy
    obtain ⟨m,⟨_,p⟩,l⟩ := hy.exists_gt n
    refine ⟨m,l.le,fun i hi => ?_⟩
    rw [test_flat]
    exact p (origin h₀,u i) (Finset.mem_image_of_mem (fun j => (origin h₀,u j)) (Finset.mem_range.mpr hi))
  exact ae_of_ae_map c.z.raw_measurable.aemeasurable e

open Indexing

theorem map_project (s : ℕ → Member (carrier h₀)) :
    c.z.law.map (project h₀ s ∘ c.z.raw) = marginal h₀ ν s := by
  rw [← Law.Cube.map_map _ (project_measurable h₀) c.z.raw_measurable,c.projected,
    Law.Cube.map_map _ (project_measurable h₀) (flatten_measurable h₀)]
  rfl

end Chart

end Registry

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
