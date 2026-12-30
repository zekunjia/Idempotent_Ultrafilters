module

public import Idempotent_Ultrafilters.MassLedgerInput

/-! # Repeating the unshifted answers preserves ground prices -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Filter
open scoped Classical Topology

variable {N : Set V}

set_option synthInstance.maxSize 512

variable {B : V} {μ : ProbabilityMeasure (Signals N B)}

/-- Ignore all but the original answers while leaving every seed bit unchanged. -/
def flatten (h : TransitiveZF N) (y : Signals N B) : Signals N B
  | .inl n => y (.inl n)
  | .inr (_,t) => y (.inr (origin h,t))

theorem flatten_measurable (h : TransitiveZF N) : Measurable (flatten (B := B) h) := by
  apply Measurable.of_eval
  rintro (n|⟨g,t⟩) <;> exact measurable_pi_apply _

theorem flatten_continuous (h : TransitiveZF N) : Continuous (flatten (B := B) h) := by
  apply continuous_pi
  rintro (n|⟨g,t⟩) <;> exact continuous_apply _

namespace Ground

private noncomputable def retract (N : Set V) (B x : V) :=
  ZFSet.sep (fun a => (a ∈ ZFSet.omega ∧ a ∈ x) ∨
    (a ∉ ZFSet.omega ∧ ZFSet.pair ∅ (rightPart a) ∈ x)) (coords N B)

private theorem retract_term (h : TransitiveZF N) (mb : B ∈ N) :
    Endomap N (retract N B) := by
  intro k x tx
  have a := first N k
  have o := a.mem (Term.param h.infinity)
  apply (Term.param (coords_mem h mb)).comprehend h
  exact (o.and (a.mem tx.weaken)).or (o.neg.and
    (((Term.param h.empty).pair (a.rightPart h) h).mem tx.weaken))

private theorem signals_retract (h : TransitiveZF N) (x : V) :
    signals N B (retract N B x) = flatten h (signals N B x) := by
  funext j
  rcases j with n|⟨g,t⟩ <;> apply Bool.eq_iff_iff.mpr
  · simp only [signals,flatten,decide_eq_true_eq,retract,ZFSet.mem_sep,nat_coords,
      nat_mem_omega,true_and,not_true_eq_false,false_and,or_false]
  · simp only [signals,flatten,decide_eq_true_eq,retract,ZFSet.mem_sep,
      pair_coords g.property t.property,pair_not_omega,rightPart_pair,origin,
      true_and,false_and,false_or,not_false_eq_true]
    exact ⟨fun a => decide_eq_true a,fun a => of_decide_eq_true a⟩

private theorem source_active (h : TransitiveZF N) (mb : B ∈ N)
    (A : Set (Signals N B)) (ha : IsClopen A) :
    ZFSet.sep (fun x => signals N B x ∈ A) (world N B) ∈ active N B B := by
  apply (active_alg h mb mb).clopen (signals N B) _ A ha
  rintro (n | ⟨g,t⟩) <;> simp only [signals,decide_eq_true_eq]
  · exact bit_supported h (coords_mem h mb) (nat_coords N B n) (nat_coords N B n)
  · exact bit_supported h (coords_mem h mb) (pair_coords g.property t.property)
      (pair_coords g.property t.property)

/-- Precompose the price reader with inverse image under the internal
retraction. Only the clopen prices of the input measure are used. -/
theorem flattened (g : Ground N B μ) (h : TransitiveZF N) (mb : B ∈ N) :
    Ground N B (μ.map (flatten h)) := by
  obtain ⟨L,ml,code⟩ := g
  let p := fun A => readWeight L (inverse (world N B) (retract N B) A)
  have coded : Internal N p := fun ta =>
    readWeight_internal h ml (inverse_internal h (world_mem h mb) (retract_term h mb) ta)
  obtain ⟨K,mk,ck⟩ := coded.code h (active_alg h mb mb).family
  refine ⟨K,mk,fun A ha i j => ?_⟩
  rw [ck _ (source_active h mb A ha),measureReal_def,
    ProbabilityMeasure.map_apply' _ (flatten_measurable h).aemeasurable (Law.Cube.measurable ha)]
  have eq : inverse (world N B) (retract N B)
      (ZFSet.sep (fun x => signals N B x ∈ A) (world N B)) =
      ZFSet.sep (fun x => signals N B x ∈ flatten h ⁻¹' A) (world N B) := by
    ext x
    rw [mem_inverse,ZFSet.mem_sep,ZFSet.mem_sep,mem_preimage,signals_retract h]
    apply and_congr_right
    intro hx
    exact and_iff_right (mem_internalPower.mpr
      ⟨Endomap.closed (retract_term h mb) (mem_internalPower.mp hx).1,
        fun _ a => (ZFSet.mem_sep.mp a).1⟩)
  unfold p
  rw [eq,readWeight_eq ⟨measureReal_nonneg,
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
    (code _ (ha.preimage (flatten_continuous h))),measureReal_def]

end Ground

namespace Realization

variable {d : Model N} (z : Realization d) {ν : ProbabilityMeasure (Signals N d.B)}

theorem flat_answer (law : z.law.map z.raw = ν.map (flatten d.model))
    (g : Member (masks N)) (t : Member d.B) :
    ∀ᵐ y ∂z.law.toMeasure, z.raw y (.inr (g,t)) = z.raw y (.inr (origin d.model,t)) := by
  have m : MeasurableSet {x : Signals N d.B | x (.inr (g,t)) = x (.inr (origin d.model,t))} :=
    measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
  have e : ∀ᵐ x ∂(z.law.map z.raw).toMeasure, x (.inr (g,t)) = x (.inr (origin d.model,t)) := by
    rw [law]
    exact (ae_map_iff (flatten_measurable d.model).aemeasurable m).mpr
      (Eventually.of_forall fun _ => rfl)
  exact ae_of_ae_map z.raw_measurable.aemeasurable e

theorem flat_answers (hm : N.Countable) (law : z.law.map z.raw = ν.map (flatten d.model)) :
    ∀ᵐ y ∂z.law.toMeasure, ∀ (g : Member (masks N)) (t : Member d.B),
      z.raw y (.inr (g,t)) = z.raw y (.inr (origin d.model,t)) := by
  let _ := countable_member d.model hm d.mb
  let _ := countable_member d.model hm (masks_mem d.model)
  exact ae_all_iff.mpr fun g => ae_all_iff.mpr (z.flat_answer law g)

end Realization

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
