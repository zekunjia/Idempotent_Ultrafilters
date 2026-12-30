module

public import Idempotent_Ultrafilters.MassLedgerSpace

/-! # A joint probability law for every internal stream -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Filter
open scoped Classical Topology

variable {N : Set V}

set_option synthInstance.maxSize 512

namespace Model

variable (d : Model N)

theorem bits_active (i : ℕ) (s : Member d.events) :
    ZFSet.sep (fun x => d.bits i x s = true) d.stage.X ∈ d.stage.C := by
  have e := ((d.mem_events _).mp s.property).2.2.1 i
  have eq : ZFSet.sep (fun x => d.bits i x s = true) d.stage.X = readAt s.val i := by
    ext x
    simp only [bits,ZFSet.mem_sep,decide_eq_true_eq]
    exact and_iff_right_of_imp (fun a => d.stage.alg.sub _ e a)
  rw [eq]
  exact e

/-- The same ultrafilter limit is taken for all finite observations. -/
noncomputable def realize (hm : N.Countable) : Realization d := by
  let _ := countable_member d.model hm d.events_mem
  let P := fun i => Classical.choose (d.charge.realize d.model d.stage.alg.space (d.bits i))
  let L := Law.Cube.limit (Ultrafilter.of (atTop : Filter ℕ)) P
  refine ⟨Classical.choose L,fun A ha => ?_⟩
  have lim := (ENNReal.tendsto_toReal (measure_ne_top (Classical.choose L).toMeasure A)).comp
    (Classical.choose_spec L A ha)
  exact lim.congr' (Eventually.of_forall fun i =>
    Classical.choose_spec (d.charge.realize d.model d.stage.alg.space (d.bits i)) A ha
      (d.model.transitive d.stage.alg.family (d.stage.alg.clopen _ (d.bits_active i) A ha)))

end Model

namespace Realization

variable {d : Model N} (z : Realization d) {s : V}

theorem eval_of_event (hs : d.stage.Event s) (y : d.Sample) :
    z.eval s y = y ⟨s,(d.mem_events _).mpr hs⟩ := by
  simp [eval,(d.mem_events _).mpr hs]

theorem eval_bits (hs : d.stage.Event s) (i : ℕ) (x : V) :
    z.eval s (d.bits i x) = true ↔ x ∈ readAt s i := by
  rw [z.eval_of_event hs]
  simp only [Model.bits,decide_eq_true_eq]

theorem continuous_eval (s : V) : Continuous (z.eval s) := by
  unfold eval
  by_cases a : s ∈ d.events
  · simp only [dite_eq_left a]
    exact continuous_apply _
  · simp only [dite_eq_right a]
    exact continuous_const

theorem measurable_eval (s : V) : Measurable (z.eval s) := by
  unfold eval
  by_cases a : s ∈ d.events
  · simp only [dite_eq_left a]
    exact measurable_pi_apply _
  · simp only [dite_eq_right a]
    exact measurable_const

theorem clopen_eval (s : V) : IsClopen {y | z.eval s y = true} :=
  (isClopen_discrete {true}).preimage (z.continuous_eval s)

theorem volume_eq (hs : d.stage.Event s) :
    z.law.toMeasure.real {y | z.eval s y = true} = volume d.w s := by
  have eq (i : ℕ) : ZFSet.sep (fun x => z.eval s (d.bits i x) = true) d.stage.X =
      readAt s i := by
    ext x
    rw [ZFSet.mem_sep,z.eval_bits hs]
    exact and_iff_right_of_imp (fun a => d.stage.alg.sub _ (hs.2.2.1 i) a)
  have r := z.reads _ (z.clopen_eval s)
  simp only [mem_ofPred_eq,eq] at r
  exact tendsto_nhds_unique r ((hs.2.tendsto d.model d.stage.alg d.charge).mono_left
    (Ultrafilter.of_le _))

end Realization

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
