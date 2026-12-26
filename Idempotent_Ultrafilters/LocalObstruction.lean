module

public import Idempotent_Ultrafilters.Continuum

/-! # Consequences of a local idempotent evaluation under CH -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law

open MeasureTheory Words Set

/-- A single fair, invariant table law obstructs every countable
catalog. In particular, the choice of catalog can depend on the law. -/
theorem local_obstruction {G : Indices} {q : Evaluation} {X : Set ℕ}
    (ch : Cardinal.continuum.{0} = Cardinal.aleph 1)
    (h : LocalIdempotent G q X) (hg : Rich G) (hs : ShiftClosed G) (hx : X.Infinite)
    (hl : Uniformizes G (endpoint q lo) X) (hh : Uniformizes G (endpoint q hi) X) :
    ∃ R : Family, Total R ∧ Coherent R ∧
      ∃ μ : ProbabilityMeasure TablePoint, Cube.marginal μ Sum.inl = fair ∧
        (∀ a, μ.map (tableAction a) = μ) ∧
        ∀ D : Catalog, let ν := μ.val.map D.observe
        (∀ b, NullMeasurableSet (Favored R Prod.fst (Realizes D.tests) b) ν) →
          ¬ ∀ᵐ s ∂ν, Readable R D.tests s := by
  obtain ⟨_,ho⟩ := Bases.short_iff.mpr ch
  obtain ⟨_,hj,_⟩ := h.passing_of_ramsey hg hs hx hl hh
  obtain ⟨R,ht,hc⟩ := hj.coherent_family
  exact ⟨R,ht,hc,simultaneous_exclusion ho ht hc⟩

end Idempotent_Ultrafilters.Law
