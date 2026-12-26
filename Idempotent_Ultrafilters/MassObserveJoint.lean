module

public import Idempotent_Ultrafilters.MassObserveTerms
public import Idempotent_Ultrafilters.LawSingleBorel
public import Idempotent_Ultrafilters.TransferExtraRelocate

/-! # A complete catalog with both one-sample and two-sample conclusions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law Law.Orbit

set_option synthInstance.maxSize 512
variable (d : System N W v R)

namespace ListAll

variable {d} (l : d.ListAll) (c : Word ≃ ℕ)

theorem available_pos (h : TransitiveZF W) (inc : N ⊆ W) :
    omegaGraph (fun i => (l.pos i).val) ∈ W :=
  d.relocate_sequence h inc l.entry l.available

noncomputable def law := d.law.map (sample c.toEmbedding l.pos)

theorem fair : (l.law c).map Prod.fst = Law.fair := by
  rw [law,Law.Cube.map_map _ measurable_fst (sample_measurable _ _)]
  exact d.fair _

theorem joint (h : TransitiveZF W) (inc : N ⊆ W) (hm : N.Countable) (hv : Set.univ ∈ v) :
    ∃ C : Catalog, let L := Listing.ofCatalog C
      (∃ U : Set Sample, MeasurableSet U ∧ (l.law c).toMeasure U = 1 ∧
        ∀ z ∈ U, d.Single l.pos c.toEmbedding L.tests Set.univ z) ∧
      ∀ A ∈ reals W, ∀ X ∈ reals W, X ⊆ R → X.Infinite →
        ∃ π : ProbabilityMeasure Triple,
          Coupling L (l.law c).toMeasure (c ⁻¹' A) π ∧ Meets L (c ⁻¹' A) π X := by
  obtain ⟨C,e⟩ := l.catalog c hv
  refine ⟨C,l.complete.borel hm hv e,?_⟩
  intro A ha X hx sx xi
  refine d.uniform.triple (l.available_pos h inc) ?_ e ha hx sx xi
  intro i j he
  exact congrArg l.pos (C.inj he)

end ListAll

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
