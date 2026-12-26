module

public import Idempotent_Ultrafilters.ProjectiveLaw
public import Idempotent_Ultrafilters.TableCoupling

/-! # Reading the two translated profiles from a single invariant law -/

@[expose] public section

open Filter MeasureTheory Set
open scoped symmDiff Classical

namespace Idempotent_Ultrafilters.Law

open Words

theorem move_twice (a : Shift) (x : TablePoint) : tableAction a (tableAction a x) = x := by
  funext k
  cases k with
  | inl w => simp [tableAction]
  | inr p => simp [tableAction,add_assoc,Shift.exp]

theorem move_zero (x : TablePoint) : tableAction 0 x = x := by
  funext k
  cases k <;> simp [tableAction,Shift.mask_zero]

namespace Catalog

def observe (C : Catalog) (x : TablePoint) : Sample :=
  (fun w => x (.inl w),fun i => x (.inr (0,C.term i)))

theorem measurable_observe (C : Catalog) : Measurable C.observe := by
  unfold observe
  exact (measurable_pi_iff.mpr fun w => measurable_pi_apply (Sum.inl w : Word ⊕ Shift × Term)).prodMk
    (measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inr (0,C.term i) : Word ⊕ Shift × Term))

theorem mask_move (C : Catalog) (a : Shift) (x : TablePoint) :
    support (Shift.mask a) =
      support (C.observe x).1 ∆ support (C.observe (tableAction a x)).1 := by
  ext w
  simp only [support,observe,tableAction,Sum.elim_inl,mem_ofPred_eq,mem_symmDiff]
  cases x (.inl w) <;> cases Shift.mask a w <;> decide

theorem equation_observe (C : Catalog) (a : Shift) (x : TablePoint) (n i : ℕ)
    (h : x ∈ tableTest (a,C.term i) n) :
    C.tests i (C.observe (tableAction a x)) n = (C.observe (tableAction a x)).2 i := by
  have he : C.answers i (C.observe (tableAction a x)) =
      fun k => (((C.term i).child k).map fun t => x (.inr (a,t))).getD false := by
    funext k
    rw [C.child]
    unfold answers
    cases C.index i k <;> simp [observe,tableAction]
  unfold tests
  rw [he]
  simp only [observe,tableAction,Sum.elim_inr,Sum.elim_inl,zero_add]
  exact h

theorem paired_of_recurs (C : Catalog) {v : Filter ℕ}
    {μ : ProbabilityMeasure TablePoint} (ht : ∀ a, Measurable (tableAction a))
    (hi : ∀ a, μ.map (tableAction a) = μ) (hr : Recurs μ v tableTest)
    (A : Mask) (X : Set ℕ) (hx : X ∈ v) :
    Coupled (μ.val.map C.observe) (Paired C.tests A X) := by
  obtain ⟨a,ha⟩ := Shift.onto (bits A)
  have h : support (Shift.mask a) = A := by rw [ha,support_bits]
  have hμ : IsProbabilityMeasure μ.val := μ.property
  have he : μ.val.map (tableAction a) = μ.val := congrArg Subtype.val (hi a)
  refine table_pair C.measurable_observe rfl (ht a) he (move_twice a)
    C.measurable_tests (fun x => h.symm.trans (C.mask_move a x)) ?_
  intro L
  let E := (L.image (fun i => ((0 : Shift),C.term i))) ∪ L.image (fun i => (a,C.term i))
  filter_upwards [hr X hx E] with x heq
  intro b
  obtain ⟨n,hn,hb,hh⟩ := heq b
  refine ⟨n,hn,hb,fun i hi => ?_⟩
  have e := C.equation_observe 0 x n i
    (hh _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun j => (0,C.term j)) hi)))
  rw [move_zero] at e
  exact ⟨e,C.equation_observe a x n i
    (hh _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j => (a,C.term j)) hi)))⟩

/-- One law works simultaneously for every translation and every
reservoir in the filter. Its first marginal consists of independent fair bits. -/
theorem paired_law (C : Catalog) {v : Filter ℕ} (hv : ∀ H ∈ v, H.Infinite) :
    ∃ ν : ProbabilityMeasure Sample, ν.map Prod.fst = fair ∧
      ∀ A X, X ∈ v → Coupled ν.val (Paired C.tests A X) := by
  obtain ⟨μ,hf,hi,hr⟩ := table_law hv
  refine ⟨μ.map C.observe,?_,fun A X hx =>
    C.paired_of_recurs tableAction_measurable hi hr A X hx⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_fst C.measurable_observe]
  exact congrArg Subtype.val hf

end Catalog

end Idempotent_Ultrafilters.Law
