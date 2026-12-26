module

public import Idempotent_Ultrafilters.LawExtraUniform
public import Idempotent_Ultrafilters.LawExtraListing

/-! # Symmetric laws on a base field and two translated answer sequences -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law.Orbit

open MeasureTheory Set Words Filter
open scoped Classical symmDiff

abbrev Triple := (Word → Bool) × (ℕ → Bool) × (ℕ → Bool)

def first (z : Triple) : Sample := (z.1,z.2.1)

noncomputable def second (A : Mask) (z : Triple) : Sample :=
  (fun i => z.1 i ^^ bits A i,z.2.2)

noncomputable def flip (A : Mask) (z : Triple) : Triple :=
  ((second A z).1,z.2.2,z.2.1)

def Consistent (C : Listing) (a : ℕ → Bool) :=
  ∀ i j, C.term i = C.term j → a i = a j

def Matching (C : Listing) (A : Mask) (z : Triple) :=
  Consistent C z.2.1 ∧ Consistent C z.2.2 ∧ (A = ∅ → z.2.1 = z.2.2)

structure Coupling (C : Listing) (ν : Measure Sample) (A : Mask)
    (π : ProbabilityMeasure Triple) : Prop where
  matching : ∀ᵐ z ∂π.toMeasure, Matching C A z
  left : π.toMeasure.map first = ν
  right : π.toMeasure.map (second A) = ν
  swap : π.toMeasure.map (flip A) = π.toMeasure

/-- The same joint law may meet many recurrence constraints, each almost surely. -/
def Meets (C : Listing) (A : Mask) (π : ProbabilityMeasure Triple) (X : Set ℕ) :=
  ∀ᵐ z ∂π.toMeasure, JointFinite C.tests X (first z) (second A z)

theorem measurable_first : Measurable first :=
  measurable_fst.prodMk measurable_snd.fst

theorem measurable_second (A : Mask) : Measurable (second A) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun i => ?_) measurable_snd.snd
  have hm : Measurable (fun z : Triple => z.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  exact (measurable_of_countable (fun b : Bool => b ^^ bits A i)).comp hm

theorem measurable_flip (A : Mask) : Measurable (flip A) :=
  (measurable_second A).fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)

theorem measurable_matching (C : Listing) (A : Mask) :
    MeasurableSet {z | Matching C A z} := by
  have m : MeasurableSet {a | Consistent C a} := by
    simp only [Consistent,ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => ?_
    exact measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
  simp only [Matching,ofPred_and,ofPred_forall]
  exact (m.preimage measurable_snd.fst).inter
    ((m.preimage measurable_snd.snd).inter (MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun measurable_snd.fst measurable_snd.snd))

/-- Joint finite recurrence in the triple coordinates implies the usual
two-sample formulation. -/
theorem Coupling.coupled {C : Listing} {ν : Measure Sample} {A : Mask}
    {π : ProbabilityMeasure Triple} (e : Coupling C ν A π)
    {X : Set ℕ} (h : Meets C A π X) :
    Coupled ν (Paired C.tests A X) := by
  let f := fun z => (first z,second A z)
  have hm : Measurable f := measurable_first.prodMk (measurable_second A)
  refine ⟨(π.map f).toMeasure,(π.map f).property,?_,?_,?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst hm]
    exact e.left
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd hm]
    exact e.right
  · rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff hm.aemeasurable (paired_measurable C.measurable_tests A X)).mpr
    filter_upwards [h] with z hz
    refine ⟨?_,hz⟩
    ext i
    simp only [first,second,f,support,mem_symmDiff,mem_ofPred_eq]
    by_cases hi : i ∈ A <;> cases ht : z.1 i <;> simp [bits,hi]

/-- Select the shift with precisely the desired support. -/
noncomputable def translate (A : Mask) : Shift :=
  if A = ∅ then 0 else (Shift.onto (bits A)).choose

theorem mask_translate (A : Mask) : Shift.mask (translate A) = bits A := by
  by_cases h : A = ∅
  · subst A
    funext i
    simp [translate,Shift.mask_zero,bits]
  · rw [translate,ite_eq_right h]
    exact (Shift.onto (bits A)).choose_spec

noncomputable def observe (C : Listing) (A : Mask) (x : TablePoint) : Triple :=
  ((C.observe x).1,(C.observe x).2,(C.observe (tableAction (translate A) x)).2)

theorem observe_measurable (C : Listing) (A : Mask) : Measurable (observe C A) :=
  C.measurable_observe.fst.prodMk (C.measurable_observe.snd.prodMk
    (C.measurable_observe.comp (tableAction_measurable (translate A))).snd)

theorem observe_matching (C : Listing) (A : Mask) (x : TablePoint) :
    Matching C A (observe C A x) := by
  have eq (y : TablePoint) : Consistent C (C.observe y).2 := by
    intro i j h
    change y (.inr (0,C.term i)) = y (.inr (0,C.term j))
    rw [h]
  refine ⟨eq x,eq (tableAction (translate A) x),?_⟩
  rintro rfl
  simp [observe,translate,move_zero]

theorem second_observe (C : Listing) (A : Mask) (x : TablePoint) :
    second A (observe C A x) = C.observe (tableAction (translate A) x) := by
  unfold second
  rw [← mask_translate]
  rfl

theorem coupling (C : Listing) (A : Mask) {μ : ProbabilityMeasure TablePoint}
    (hi : ∀ a, μ.map (tableAction a) = μ) :
    Coupling C (μ.val.map C.observe) A (μ.map (observe C A)) := by
  have hm := observe_measurable C A
  have eq : μ.toMeasure.map (tableAction (translate A)) = μ.toMeasure :=
    congrArg Subtype.val (hi (translate A))
  constructor
  · rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff hm.aemeasurable (measurable_matching C A)).mpr
      (Eventually.of_forall (observe_matching C A))
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_first hm]
    rfl
  · have h : second A ∘ observe C A = C.observe ∘ tableAction (translate A) :=
      funext (second_observe C A)
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (measurable_second A) hm,
      h,← Measure.map_map C.measurable_observe (tableAction_measurable _),eq]
    rfl
  · have h : flip A ∘ observe C A = observe C A ∘ tableAction (translate A) := by
      funext x
      simp only [Function.comp_apply,flip,second_observe]
      simp only [observe,move_twice]
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (measurable_flip A) hm,
      h,← Measure.map_map hm (tableAction_measurable _),eq]

end Idempotent_Ultrafilters.Law.Orbit
