module

public import Idempotent_Ultrafilters.LawAbsoluteCode
public import Idempotent_Ultrafilters.ProjectiveCube
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Transfer of event probabilities and approximation errors

Only masses of individual assignments on finite sets of coordinates
are compared. The point spaces and even the point types may differ.
The same finite truth table approximates the event on either side.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal symmDiff

namespace Idempotent_Ultrafilters.Law.Cube

variable {I Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

structure Agree (μ : ProbabilityMeasure Ω) (X : Ω → I → Bool)
    (ν : ProbabilityMeasure Ω') (Y : Ω' → I → Bool) : Prop where
  left : Measurable X
  right : Measurable Y
  atom : ∀ (J : Finset I) (b : J → Bool),
    μ.val {x | J.restrict (X x) = b} = ν.val {y | J.restrict (Y y) = b}

namespace Agree

variable {μ : ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω'}
    {X : Ω → I → Bool} {Y : Ω' → I → Bool} (h : Agree μ X ν Y)

theorem of_map_eq (hx : Measurable X) (hy : Measurable Y)
    (e : μ.map X = ν.map Y) : Agree μ X ν Y := by
  refine ⟨hx,hy,fun J b => ?_⟩
  have a : MeasurableSet ((Event.table J {b}).body) := Event.measurable _
  have m := congrArg (fun p : ProbabilityMeasure (I → Bool) =>
    (p : Measure (I → Bool)) (Event.table J {b}).body) e
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_apply hx a,Measure.map_apply hy a] at m
  exact m

include h

theorem distribution : μ.map X = ν.map Y := by
  apply ext_fin
  intro J
  let f := cut (Subtype.val : J → I)
  have hf : Measurable f := cut_measurable _
  unfold marginal
  rw [map_map μ hf h.left,map_map ν hf h.right]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_singleton
  intro b
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (hf.comp h.left) (measurableSet_singleton _),
    Measure.map_apply (hf.comp h.right) (measurableSet_singleton _)]
  exact h.atom J b

theorem post {K : Type*} {f : (I → Bool) → K → Bool} (hf : Measurable f) :
    Agree μ (f ∘ X) ν (f ∘ Y) := by
  apply of_map_eq (hf.comp h.left) (hf.comp h.right)
  rw [← map_map μ hf h.left,← map_map ν hf h.right,h.distribution]

theorem measure {A : Set (I → Bool)} (a : MeasurableSet A) :
    μ.val (X ⁻¹' A) = ν.val (Y ⁻¹' A) := by
  rw [← Measure.map_apply h.left a,← Measure.map_apply h.right a]
  exact congrArg (fun p : ProbabilityMeasure (I → Bool) => p.val A) h.distribution

theorem coded (c : Event I) : μ.val (c.read X) = ν.val (c.read Y) := by
  rw [← c.preimage,← c.preimage]
  exact h.measure c.measurable

/-- The probability on the second space of the event read on a block
of coordinates is exactly its probability under the first marginal.
The block need not be countable for a specified code. -/
theorem restriction (s : Set I) (c : Event s) :
    ν.val (c.read (cut (Subtype.val : s → I) ∘ Y)) =
      (marginal (μ.map X) (Subtype.val : s → I)).val c.body := by
  rw [← c.preimage,h.distribution,marginal,map_map ν (cut_measurable _) h.right]
  exact (Measure.map_apply ((cut_measurable _).comp h.right) c.measurable).symm

theorem countable_block {s : Set I} (hs : s.Countable) {A : Set (s → Bool)}
    (ha : @MeasurableSet _ (borel _) A) :
    ν.val ((cut (Subtype.val : s → I) ∘ Y) ⁻¹' A) =
      (marginal (μ.map X) (Subtype.val : s → I)).val A := by
  have := hs.to_subtype
  obtain ⟨c,rfl⟩ := (Event.borel_iff A).mp ha
  rw [c.preimage]
  exact h.restriction s c

theorem error (d c : Event I) :
    μ.val (d.read X ∆ c.read X) = ν.val (d.read Y ∆ c.read Y) := by
  simpa only [preimage_symmDiff,Event.preimage] using
    h.measure (d.measurable.symmDiff c.measurable)

theorem approximate (c : Event I) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ (J : Finset I) (A : Set (J → Bool)),
      μ.val ((Event.table J A).read X ∆ c.read X) < ε ∧
      ν.val ((Event.table J A).read Y ∆ c.read Y) < ε := by
  have : IsProbabilityMeasure (μ.map X).val := (μ.map X).property
  have cover : ∃ D : Set (Set (I → Bool)), D.Countable ∧
      D ⊆ measurableCylinders (fun _ => Bool) ∧ (μ.map X).val (⋃₀ D)ᶜ = 0 :=
    ⟨{univ},countable_singleton _,singleton_subset_iff.mpr (univ_mem_measurableCylinders _),
      by simp⟩
  obtain ⟨U,m,t⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders cover generateFrom_measurableCylinders.symm c.measurable he
  have u := MeasurableSet.of_mem_measurableCylinders m
  change μ.val.map X (U ∆ c.body) < ε at t
  rw [Measure.map_apply h.left (u.symmDiff c.measurable),preimage_symmDiff,c.preimage] at t
  obtain ⟨J,A,_,rfl⟩ := (mem_measurableCylinders _).mp m
  refine ⟨J,A,t,?_⟩
  rw [← h.error]
  exact t

end Agree

end Idempotent_Ultrafilters.Law.Cube
