module

public import Idempotent_Ultrafilters.LawInternalWitnessTrace
public import Idempotent_Ultrafilters.LawInternalWitnessMain

/-!
# Internal samples in every large coded Borel set

The probability is evaluated on the ambient interpretation of the code.
Both samples and the same infinite realizing set belong to the collapse
extension. Only the addressed rows of the sample need to be read.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.Bundle

open ForcingName Set Words MeasureTheory Collapse Rel.Profile.Tag

set_option synthInstance.maxSize 512

variable {M D : Set V} {K : V} {G : Set (P K)}
  {e : InaccessibleCut M D K} {h : TransitiveZF M} {F : Words.Family} {r : Set ℕ}
  (b : Bundle e h G F r) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)

include hc hg

theorem internal_witness_of_positive :
    let W := (site h e.height).ext G
    let ν := (b.listing.law numbers).toMeasure
    let T := Rel.Profile.Tag.reading b.listing.address
    ∀ L : Set Law.Sample, Sample.PositiveCode W L → MeasurableSet L → 1 / 2 < ν.real L →
      ∀ A ∈ reals W, ∀ X ∈ reals W, X ⊆ b.reservoir → X.Infinite →
        ∃ z ∈ L, raw z ∈ reals W ∧ ∃ t ∈ L, raw t ∈ reals W ∧
          Arrays.mask A = symmDiff (support z.1) (support t.1) ∧
          ∃ Y ∈ reals W, Y ⊆ X ∧ Y.Infinite ∧ Law.Realizes T z Y ∧ Law.Realizes T t Y := by
  intro W ν T L c m mass A ma X mx sub inf
  have hw := (site h e.height).generic_extension h hg
  have dc := ((site h e.height).full_choice h hg.1 hw hc).dependentChoice hw
  exact c.witness hw dc ma mx (b.listing.index hw (b.mid.sub hg))
    (b.pairs hg _ ma _ mx sub inf) b.reads_copies m mass

/-- Both membership assertions also hold in the internal trace. -/
theorem internal_witness :
    let W := (site h e.height).ext G
    let ν := (b.listing.law numbers).toMeasure
    let T := Rel.Profile.Tag.reading b.listing.address
    ∀ L : Set Law.Sample, Sample.BorelCode W L → 1 / 2 < ν.real L →
      ∀ A ∈ reals W, ∀ X ∈ reals W, X ⊆ b.reservoir → X.Infinite →
        ∃ z ∈ L, raw z ∈ reals W ∧ ∃ t ∈ L, raw t ∈ reals W ∧
          Arrays.mask A = symmDiff (support z.1) (support t.1) ∧
          ∃ Y ∈ reals W, Y ⊆ X ∧ Y.Infinite ∧ Law.Realizes T z Y ∧ Law.Realizes T t Y := by
  intro W ν T L c
  exact b.internal_witness_of_positive hc hg L c.1 c.measurable

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.Bundle
