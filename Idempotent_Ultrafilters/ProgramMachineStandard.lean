module

public import Idempotent_Ultrafilters.SecondStandard

/-! # Standard behaviour and separation of the two compiled generators -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

open Lambda Lambda.Henkin
open Internal.Jump.Verification

theorem generator_run {p : Pure} (g : Frame.Compiler p) (a w : ℕ) :
    run (Nat.pair (Frame.indexNat g.code a) (Nat.pair w (g.program.fuel (Nat.pair a w)))) =
    some (p.val (fun _ => Nat.pair a w)) := by
  simpa only [g.specialized,Pure.val,Pure.val_num] using g.program.bound a w

theorem generator_total {p : Pure} (g : Frame.Compiler p) (a w : ℕ) :
    Frame.stopped (Nat.pair (Frame.indexNat g.code a)
      (Nat.pair w (g.program.fuel (Nat.pair a w)))) = 1 := by
  simp [Frame.stopped,generator_run]

theorem pure_subst (t : Pure) (q : ℕ → Pure) (e : ℕ → ℕ) :
    (t.subst q).val e = t.val (fun i => (q i).val e) := by
  induction t <;> simp only [Pure.subst,Pure.val, *]

theorem generator_sound {p : Pure} (g : Frame.Compiler p) (a u : ℕ)
    (s : Frame.stopped (Nat.pair (Frame.indexNat g.code a) u) ≠ 0) :
    Frame.output (Nat.pair (Frame.indexNat g.code a) u) = p.val (fun _ => Nat.pair a u.unpair.1) := by
  let e := FiniteTest.args 0 a u 0 0
  have h := (g.program.correct e).2
  simp only [Frame.TraceGenerator.sound,Tables.nz,Tables.is0,Tables.O,Frame.RelFormula.val,
    pure_subst,g.specialized,Pure.val_num,Tables.x,Tables.y,Tables.fst,Pure.pair,Pure.val] at h
  exact h s

theorem generator_positive {p : Pure} (g : Frame.Compiler p) : g.program.fuel 0 ≠ 0 := by
  intro z
  have e := generator_run g 0 0
  simp only [run,Nat.unpair_pair,show Nat.pair 0 0 = 0 from rfl,z] at e
  rw [show (Nat.unpair 0).2 = 0 from rfl,Nat.Partrec.Code.evaln] at e
  contradiction

open Second.System Encodable

theorem stage_value : Frame.stageTerm.val (fun _ => Nat.pair 0 1) =
    encode ([(0,1)] : Internal.Jump.Trace) := by
  have base := (Tables.valid_tests (onNaturals Set.univ).carrier).mp
    fun p m => (nat_valid Set.univ p).mpr (Tables.standard_tests p m)
  let C := full_base.model base
  rw [← nat_calc Set.univ]
  change C.calc (fun _ => Nat.pair 0 1) Frame.stageTerm = _
  rw [show C.calc (fun _ => Nat.pair 0 1) Frame.stageTerm = C.stageTrace (Nat.pair 0 1)
    from Classical.choose_spec Frame.stage_uniform C (Nat.pair 0 1)]
  unfold Frame.stageTrace
  dsimp only
  rw [ite_eq_left (show C.left (C.right (C.left (Nat.pair 0 1))) = C.zero from rfl)]
  rfl

theorem generators_distinct : Frame.projector.code ≠ Frame.stageMachine.code := by
  intro e
  let u := Nat.pair 1 (Frame.projector.program.fuel (Nat.pair 0 1))
  have stopped : Frame.stopped (Nat.pair (Frame.indexNat Frame.projector.code 0) u) ≠ 0 := by
    rw [show Frame.stopped (Nat.pair (Frame.indexNat Frame.projector.code 0) u) = 1 from
      generator_total Frame.projector 0 1]
    decide
  have a := generator_sound Frame.projector 0 u stopped
  rw [e] at a stopped
  have b := generator_sound Frame.stageMachine 0 u stopped
  have d := a.symm.trans b
  rw [show u.unpair.1 = 1 by simp [u],stage_value] at d
  change encode ([(Nat.pair 0 1,1)] : Internal.Jump.Trace) =
    encode ([(0,1)] : Internal.Jump.Trace) at d
  have := Encodable.encode_injective d
  exact (by decide : ([(Nat.pair 0 1,1)] : Internal.Jump.Trace) ≠ [(0,1)]) this

end Idempotent_Ultrafilters.Higher.PRCode
