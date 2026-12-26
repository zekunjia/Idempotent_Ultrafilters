module

public import Idempotent_Ultrafilters.FairMask
public import Idempotent_Ultrafilters.LawCubeLimit

/-!
# Characterization of the fair product law by finite translations

On a finite coordinate set each pattern can be translated into each
other one by a mask supported on those coordinates. The resulting
singleton masses determine the entire law on the product sigma algebra.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Law

open MeasureTheory Set
open scoped Classical

variable {Z : Type*}

private theorem uniform_projection (ν : ProbabilityMeasure (Z → Bool))
    (h : ∀ a : Z → Bool, {i | a i = true}.Finite → ν.map (fun x i => x i ^^ a i) = ν)
    (I : Finset Z) (x : ↥I → Bool) :
    (Fintype.card (↥I → Bool) : ℝ) * (ν.map I.restrict : Measure (↥I → Bool)).real {x} = 1 := by
  classical
  have same (y : ↥I → Bool) :
      (ν.map I.restrict : Measure (↥I → Bool)).real {x} =
        (ν.map I.restrict : Measure (↥I → Bool)).real {y} := by
    let a : Z → Bool := fun i => if hi : i ∈ I then x ⟨i,hi⟩ ^^ y ⟨i,hi⟩ else false
    have ha : {i | a i = true}.Finite := by
      refine I.finite_toSet.subset ?_
      intro i hi
      by_contra hn
      simp [a, show i ∉ I from hn] at hi
    let T := fun z : Z → Bool => fun i => z i ^^ a i
    have hm : Measurable T := Measurable.of_eval fun i =>
      (measurable_of_countable (fun b : Bool => b ^^ a i)).comp (measurable_pi_apply i)
    have pre : T ⁻¹' (I.restrict ⁻¹' {x}) =
        (I.restrict (π := fun _ : Z => Bool)) ⁻¹' {y} := by
      ext z
      change I.restrict (T z) = x ↔ I.restrict z = y
      rw [funext_iff, funext_iff]
      apply forall_congr'
      intro i
      change (z i ^^ a i) = x i ↔ z i = y i
      have e : a i = (x i ^^ y i) := by simp [a, i.property]
      rw [e]
      cases z i <;> cases x i <;> cases y i <;> decide
    simp only [measureReal_def, ProbabilityMeasure.map_apply' _ I.measurable_restrict.aemeasurable
      (measurableSet_singleton _)]
    have e : ν.map T = ν := h a ha
    conv_lhs => rw [← e]
    rw [ProbabilityMeasure.map_apply' _ hm.aemeasurable
      (I.measurable_restrict (measurableSet_singleton _)), pre]
  calc
    _ = ∑ _y : ↥I → Bool, (ν.map I.restrict : Measure (↥I → Bool)).real {x} := by simp
    _ = ∑ y : ↥I → Bool, (ν.map I.restrict : Measure (↥I → Bool)).real {y} :=
      Finset.sum_congr rfl (fun y _ => same y)
    _ = 1 := by rw [sum_measureReal_singleton]; simp

theorem fair_of_finite_shifts (ν : ProbabilityMeasure (Z → Bool))
    (h : ∀ a : Z → Bool, {i | a i = true}.Finite → ν.map (fun x i => x i ^^ a i) = ν) :
    ν = fair := by
  apply Cube.ext
  intro A ha
  obtain ⟨I,S,hs,rfl⟩ := (mem_measurableCylinders _).mp (Cube.clopen_cylinder ha)
  have same : (ν.map I.restrict : Measure (↥I → Bool)) =
      ((fair : ProbabilityMeasure (Z → Bool)).map I.restrict : Measure (↥I → Bool)) := by
    apply ext_iff_measureReal_singleton.mpr
    intro x
    have hn : (Fintype.card (↥I → Bool) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    apply mul_left_cancel₀ hn
    rw [uniform_projection ν h, uniform_projection fair (fun a _ => fair_invariant a)]
  exact ((ν.map_apply' I.measurable_restrict.aemeasurable hs).symm.trans
    (congrArg (fun μ : Measure (↥I → Bool) => μ S) same)).trans
      (fair.map_apply' I.measurable_restrict.aemeasurable hs)

end Idempotent_Ultrafilters.Law
