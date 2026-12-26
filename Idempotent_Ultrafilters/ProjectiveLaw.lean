module

public import Idempotent_Ultrafilters.ProjectiveTower
public import Idempotent_Ultrafilters.LawCubeStep
public import Idempotent_Ultrafilters.TermOrder

/-!
# An invariant recurrent law for all masks and terms

The order of the coordinates respects the immediate-subterm relation.
Every term contributes an entire orbit of answers at once; lower sections
can have any cofinality. The original bits keep their fair product law.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace Idempotent_Ultrafilters.Law

open Cube

theorem Cube.Catalogue.law {I G : Type*} [LinearOrder I] [WellFoundedLT I]
    [AddCommGroup G] (C : Catalogue I G) {v : Filter ℕ} (hv : ∀ H ∈ v, H.Infinite) :
    ∃ ν : Distribution (coords Words.Word G (univ : Set I)),
      C.system.Good v _ ν ∧ marginal ν (baseIndex univ) = fair := by
  obtain ⟨p,hp,hfair⟩ := C.base hv
  obtain ⟨ν,hν,hpres⟩ := System.term_tower hp
    (C.admissible (by intro i j _ _; trivial))
    (fun i => C.admissible (by intro k j h e; exact lt_of_le_of_lt h e))
    (fun i _ h => C.step i h)
  refine ⟨ν,hν, ?_⟩
  unfold Preserves at hpres
  have eq := congrArg (fun a => marginal a (baseIndex (G := G) (∅ : Set I))) hpres
  rw [marginal_comp] at eq
  exact eq.trans hfair

noncomputable def fullCatalogue : Catalogue Term Shift where
  mask := Shift.mask
  mask_zero := Shift.mask_zero
  mask_add := Shift.mask_add
  exp := Shift.exp
  term := id
  index t := t.child
  child := by intro i n; simp
  earlier := fun _ _ _ h => Term.child_lt h

abbrev TablePoint := (Words.Word ⊕ Shift × Term) → Bool

def tableAction (a : Shift) (x : TablePoint) : TablePoint :=
  Sum.elim (fun w => x (.inl w) ^^ Shift.mask a w) (fun e => x (.inr (e.1 + a, e.2)))

def tableTest (e : Shift × Term) (n : ℕ) : Set TablePoint :=
  {x | e.2.test (((fun w => x (.inl w) ^^ Shift.mask e.1 w),
      (fun k => ((e.2.child k).map fun t => x (.inr (e.1,t))).getD false)),n) = x (.inr e)}

theorem tableAction_measurable (a : Shift) : Measurable (tableAction a) := by
  apply Measurable.of_eval
  rintro (w | e)
  · exact (measurable_of_countable (fun b : Bool => b ^^ Shift.mask a w)).comp
      (measurable_pi_apply (Sum.inl w))
  · exact measurable_pi_apply (Sum.inr (e.1 + a, e.2))

private abbrev All := coords Words.Word Shift (univ : Set Term)

private theorem read_all (x : All → Bool) (k : Words.Word ⊕ Shift × Term) :
    Catalogue.read x k = cut allIndex x k :=
  Catalogue.read_mem x k (allIndex k).property

private theorem tableAction_eq (a : Shift) (x : All → Bool) :
    tableAction a (cut allIndex x) = cut allIndex (fullCatalogue.translate All a x) := by
  funext k
  cases k with
  | inl w =>
    change (cut allIndex x (.inl w) ^^ Shift.mask a w) =
      (Catalogue.read x (.inl w) ^^ Shift.mask a w)
    rw [read_all]
  | inr e => exact (read_all x (.inr (e.1 + a, e.2))).symm

private theorem tableTest_eq (x : All → Bool) (e : Shift × Term) (n : ℕ) :
    x ∈ fullCatalogue.test All e n ↔ cut allIndex x ∈ tableTest e n := by
  unfold Catalogue.test Catalogue.value Catalogue.shifted Catalogue.answers
  simp only [read_all, tableTest, fullCatalogue, mem_ofPred_eq, id_eq]

theorem tableTest_measurable (e : Shift × Term) (n : ℕ) :
    MeasurableSet (tableTest e n) := by
  have h : tableTest e n = cut (Subtype.val : All → _) ⁻¹' fullCatalogue.test All e n := by
    ext x
    exact (tableTest_eq (cut Subtype.val x) e n).symm
  rw [h]
  exact (cut_measurable _) (fullCatalogue.test_measurable All e n)

/-- Simultaneous recurrence under all finitely many requests, with respect
to a fixed filter of infinite sets. -/
theorem table_law {v : Filter ℕ} (hv : ∀ H ∈ v, H.Infinite) :
    ∃ ν : ProbabilityMeasure TablePoint, Cube.marginal ν Sum.inl = fair ∧
      (∀ a, ν.map (tableAction a) = ν) ∧ Recurs ν v tableTest := by
  classical
  obtain ⟨ν, hν, hfair⟩ := fullCatalogue.law hv
  refine ⟨marginal ν allIndex, ?_, ?_, ?_⟩
  · rw [marginal_comp]
    exact hfair
  · intro a
    have h := congrArg (fun p => marginal p allIndex) (hν.2.1 a)
    refine Eq.trans ?_ h
    apply ProbabilityMeasure.toMeasure_injective
    unfold marginal
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (tableAction_measurable a) (cut_measurable _),
      Measure.map_map (cut_measurable _) (fullCatalogue.system.measurable All hν.1 a)]
    exact congrArg (fun f => (ν : Measure (All → Bool)).map f) (funext (tableAction_eq a))
  · have inv : marginal (marginal ν allIndex) (Subtype.val : All → _) = ν := by
      rw [marginal_comp]
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_id
    let lift (e : Shift × Term) : fullCatalogue.system.active All := ⟨e,trivial⟩
    intro H hH J
    have ha := hν.2.2 H hH (J.image lift)
    rw [← inv] at ha
    filter_upwards [ae_of_ae_map (cut_measurable _).aemeasurable ha] with x hx
    intro b
    obtain ⟨n, hn, hb, he⟩ := hx b
    refine ⟨n, hn, hb, fun e he' => ?_⟩
    exact (tableTest_eq (cut Subtype.val x) e n).mp
      (he (lift e) (Finset.mem_image_of_mem lift he'))

end Idempotent_Ultrafilters.Law
