module

public import Idempotent_Ultrafilters.MassLedgerSupplyGroundKey

/-! # Ground prices for the full registry law -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry

open ForcingName Set Words Law.Orbit Circuit MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

variable (d : System N W v R)

namespace Supply

noncomputable def readBoard (b : Board N d.B) : Signals N (carrier d.model)
  | .inl n => LiteralCharge.bit d (.inl n) b
  | .inr (g,t) => LiteralCharge.bit d (.inr (g,representative d.model t)) b

theorem readBoard_continuous : Continuous (readBoard d) := by
  apply continuous_pi
  rintro (i|⟨g,t⟩)
  · exact d.tableBit_continuous (.inl i)
  exact d.tableBit_continuous (LiteralCharge.view d (.inr (g,representative d.model t)))

theorem readBoard_eq (hm : N.Countable) (hu : univ ∈ v) :
    supplied d = d.table.map (readBoard d) := by
  refine (Law.Cube.map_map d.table ((indexing d.model).duplicate_measurable d.model)
    (LiteralCharge.evaluate_measurable d)).trans ?_
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.map_congr
  filter_upwards [LiteralCharge.evaluate_eq d hm hu] with b hb
  funext j
  rcases j with n|⟨g,t⟩
  · exact hb (.inl n)
  have eq : Sum.inr (g,(indexing d.model).denote d.model t) =
      LiteralCharge.denote (.inr (g,representative d.model t)) :=
    congrArg Sum.inr (Prod.ext rfl (Subtype.ext (rep_eq d.model t).symm))
  exact (congrArg (LiteralCharge.evaluate d b) eq).trans (hb _)

theorem signals_assignment (n : ℕ) {x : V} (hx : x ∈ world N d.H) :
    signals N (carrier d.model) (assignment d x) = readBoard d (board N d.H d.B n x) := by
  funext j
  apply Bool.eq_iff_iff.mpr
  rcases j with i|⟨g,t⟩
  · simp only [signals,assignment,decide_eq_true_eq,ZFSet.mem_sep,nat_coords,nat_mem_omega,
      true_and,not_true_eq_false,false_and,or_false,readBoard,LiteralCharge.bit,
      d.tableBit_true _ n hx]
    rfl
  simp only [signals,assignment,decide_eq_true_eq,ZFSet.mem_sep,pair_coords g.property t.property,
    pair_not_omega,false_and,false_or,not_false_eq_true,true_and,leftPart_pair,rightPart_pair,
    gateKey_eq,LiteralCharge.onBit_key,readBoard,LiteralCharge.bit,d.tableBit_true _ n hx]

theorem source_active {B : V} (h : TransitiveZF N) (mb : B ∈ N)
    (A : Set (Signals N B)) (ha : IsClopen A) :
    ZFSet.sep (fun x => signals N B x ∈ A) (world N B) ∈ active N B B := by
  apply (active_alg h mb mb).clopen (signals N B) _ A ha
  rintro (n | ⟨g,t⟩) <;> simp only [signals,decide_eq_true_eq]
  · exact bit_supported h (coords_mem h mb) (nat_coords N B n) (nat_coords N B n)
  · exact bit_supported h (coords_mem h mb) (pair_coords g.property t.property)
      (pair_coords g.property t.property)

end Supply

open Supply

/-- Pull each clopen back through the internal assignment. The pullback
is independent of the row approximation, so the original charge prices
it exactly. A single ground code works for all clopens and all cuts. -/
theorem supplied_ground (hm : N.Countable) (hu : univ ∈ v) :
    Ground N (carrier d.model) (supplied d) := by
  let h := d.model
  let p := fun Y => d.w (inverse (world N d.H) (assignment d) Y)
  have coded : Internal N p := fun t =>
    d.charge.coded (inverse_internal h (world_mem h d.universe_mem) (assignment_term d) t)
  obtain ⟨K,mK,ck⟩ := coded.code h (active_alg h (mem h) (mem h)).family
  refine ⟨K,mK,fun A ha i j => ?_⟩
  have mr : Measurable (readBoard d) := by
    apply Measurable.of_eval
    rintro (i|⟨g,t⟩) <;> exact measurable_pi_apply _
  have mass : (supplied d).toMeasure.real A = d.table.toMeasure.real (readBoard d ⁻¹' A) := by
    rw [readBoard_eq d hm hu,measureReal_def,
      ProbabilityMeasure.map_apply' _ mr.aemeasurable (Law.Cube.measurable ha),measureReal_def]
  rw [ck _ (source_active h (mem h) A ha),mass]
  apply iff_of_eq
  apply congrArg (fun a => frac i j < a)
  symm
  refine (d.fixed_mass _ (ha.preimage (readBoard_continuous d)) ?_).2
  intro n
  ext x
  rw [ZFSet.mem_sep,mem_inverse,ZFSet.mem_sep,mem_preimage]
  refine and_congr_right fun hx => ?_
  rw [signals_assignment d n hx]
  exact (and_iff_right (assignment_mem d hx)).symm

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry
