module

public import Idempotent_Ultrafilters.MassLedgerSpaceMeaning

/-! # Projection to the seed coordinates and translated answer bits -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Filter
open scoped Classical Topology

variable {N : Set V}

set_option synthInstance.maxSize 512

namespace Model

variable (d : Model N)

abbrev Raw := (ℕ ⊕ Member (masks N) × Member d.B) → Bool

noncomputable def raw (x : V) : d.Raw
  | .inl n => Decidable.decide (nat n ∈ x)
  | .inr (g,t) => Decidable.decide (ZFSet.pair g.val t.val ∈ x)

theorem raw_active (A : Set d.Raw) (ha : IsClopen A) :
    ZFSet.sep (fun x => d.raw x ∈ A) d.stage.X ∈ d.stage.C := by
  apply d.stage.alg.clopen d.raw _ A ha
  rintro (n | ⟨g,t⟩) <;> simp only [raw,decide_eq_true_eq]
  · exact bit_supported d.model (coords_mem d.model d.mb) (nat_coords N d.B n)
      (nat_coords N d.B n)
  · exact bit_supported d.model (coords_mem d.model d.mb) (pair_coords g.property t.property)
      (pair_coords g.property t.property)

theorem bit_event {a : V} (ha : a ∈ coords N d.B) :
    d.stage.Event (constant (bit N (coords N d.B) a)) :=
  d.stage.constant_event (bit_supported d.model (coords_mem d.model d.mb) ha ha)

end Model

namespace Realization

variable {d : Model N} (z : Realization d)

noncomputable def raw (y : d.Sample) : d.Raw
  | .inl n => z.eval (constant (bit N (coords N d.B) (nat n))) y
  | .inr (g,t) => z.eval (constant (bit N (coords N d.B) (ZFSet.pair g.val t.val))) y

theorem raw_measurable : Measurable z.raw := by
  apply Measurable.of_eval
  rintro (n | ⟨g,t⟩) <;> exact z.measurable_eval _

theorem raw_continuous : Continuous z.raw := by
  apply continuous_pi
  rintro (n | ⟨g,t⟩) <;> exact z.continuous_eval _

theorem raw_bits (i : ℕ) (x : V) (hx : x ∈ d.stage.X) :
    z.raw (d.bits i x) = d.raw x := by
  have price {a : V} (ha : a ∈ coords N d.B) :
      z.eval (constant (bit N (coords N d.B) a)) (d.bits i x) = Decidable.decide (a ∈ x) := by
    apply Bool.eq_iff_iff.mpr
    rw [z.eval_bits (d.bit_event ha),readAt_constant,mem_bit,decide_eq_true_eq]
    exact and_iff_right hx
  funext j
  rcases j with n | ⟨g,t⟩
  · exact price (nat_coords N d.B n)
  · exact price (pair_coords g.property t.property)

/-- The projected measure preserves every prescribed finite observation,
including mixtures of seed bits and different translated answers. -/
theorem raw_price (A : Set d.Raw) (ha : IsClopen A) :
    (z.law.map z.raw).toMeasure.real A =
      d.w (ZFSet.sep (fun x => d.raw x ∈ A) d.stage.X) := by
  change (z.law.toMeasure.map z.raw).real A = _
  rw [measureReal_def,Measure.map_apply z.raw_measurable (Law.Cube.measurable ha)]
  apply tendsto_nhds_unique (z.reads _ (ha.preimage z.raw_continuous))
  apply tendsto_const_nhds.congr'
  apply Eventually.of_forall
  intro i
  apply congrArg d.w
  ext x
  rw [ZFSet.mem_sep,ZFSet.mem_sep,mem_preimage]
  exact and_congr_right fun hx => by rw [z.raw_bits i x hx]

end Realization

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
