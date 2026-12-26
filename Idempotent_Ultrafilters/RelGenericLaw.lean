module

public import Idempotent_Ultrafilters.ObserveTable
public import Idempotent_Ultrafilters.PureBarrier

/-!
# An ambient table law for a relative free ultrafilter

The reservoir family is a filter basis on the ambient natural numbers.
The resulting probability law is external; it is common to all catalogs
and all mask translations.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName MeasureTheory Set

variable {M : Set V}

theorem family_law (h : TransitiveZF M) {w : Mixed.Family} (hw : Mixed.FreeOn (reals M) w) :
    ∃ μ : ProbabilityMeasure Law.TablePoint, Law.Cube.marginal μ Sum.inl = Law.fair ∧
      (∀ a, μ.map (Law.tableAction a) = μ) ∧
      ∀ (C : Law.Catalog) (A : Words.Mask) (X : Set ℕ), X ∈ w →
        Law.Coupled (μ.val.map C.observe) (Law.Paired C.tests A X) := by
  let B : FilterBasis ℕ :=
    ⟨w,⟨univ,hw.univ⟩,fun hx hy => ⟨_,hw.inter hx hy,Subset.rfl⟩⟩
  have large : ∀ X ∈ B.filter, X.Infinite := by
    intro X hx
    obtain ⟨Y,hy,sub⟩ := B.mem_filter_iff.mp hx
    exact (Pure.large_infinite h hw hy).mono sub
  obtain ⟨μ,hμ,hi,hr⟩ := Law.table_law large
  refine ⟨μ,hμ,hi,fun C A X hx => ?_⟩
  exact C.paired_of_recurs Law.tableAction_measurable hi hr A X
    (B.mem_filter_iff.mpr ⟨X,hx,Subset.rfl⟩)

end Idempotent_Ultrafilters.Universe.Rel.Profile
