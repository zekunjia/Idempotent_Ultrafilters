module

public import Idempotent_Ultrafilters.CompareNames
public import Idempotent_Ultrafilters.NumericEndpoints

/-!
# A criterion excluding local idempotent evaluations

The assumptions are separated into order, local uniformization, and
probability statements. No ambient set-theoretic model is postulated.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Law

open Filter Set MeasureTheory Words

variable {R : Family} {r : Bases.OrderRel}

structure Experiment (R : Family) where
  D : Set ℕ
  infinite : D.Infinite
  catalog : Catalog
  ν : Measure Sample
  probability : IsProbabilityMeasure ν
  pairs : ∀ A X, X ⊆ D → X.Infinite → Coupled ν (Paired catalog.tests A X)
  readable : ∀ᵐ s ∂ν, Readable R catalog.tests s
  measurable : ∀ b, NullMeasurableSet (Favored R Prod.fst (Realizes catalog.tests) b) ν

/-- Comparison and the compact half bound contradict one another. -/
theorem Experiment.impossible (e : Experiment R) (ho : Bases.Short r)
    (ht : Total R) (hc : Coherent R) : False := by
  let _ : MetricSpace Sample := TopologicalSpace.metrizableSpaceMetric Sample
  let _ := e.probability
  have paired := fun A X hs hi => coupled_joint A X (e.pairs A X hs hi)
  have conull := ae_favored ht hc e.readable (e.pairs ∅ e.D Subset.rfl e.infinite)
  exact excluded ho e.infinite ht hc continuous_fst e.catalog.measurable_realizes
    (fun _ _ h => h.1) paired e.measurable conull

theorem obstruction_of_ideal {J : Set Mask} (hj : Passing J) (ho : Bases.Short r) :
    ∃ R : Family, Total R ∧ Coherent R ∧ IsEmpty (Experiment R) := by
  obtain ⟨R,ht,hc⟩ := hj.coherent_family
  exact ⟨R,ht,hc,⟨fun e => e.impossible ho ht hc⟩⟩

theorem obstruction_of_evaluation {G : Indices} {q : Evaluation} {X : Set ℕ}
    (ho : Bases.Short r) (h : LocalIdempotent G q X)
    (hg : Rich G) (hs : ShiftClosed G) (hx : X.Infinite)
    (hl : Uniformizes G (endpoint q lo) X) (hh : Uniformizes G (endpoint q hi) X) :
    ∃ R : Family, Total R ∧ Coherent R ∧ IsEmpty (Experiment R) := by
  obtain ⟨_,hj,_⟩ := h.passing_of_ramsey hg hs hx hl hh
  exact obstruction_of_ideal hj ho

end Idempotent_Ultrafilters.Law
