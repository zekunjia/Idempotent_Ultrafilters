module

public import Idempotent_Ultrafilters.ProgramJumpTests
public import Idempotent_Ultrafilters.SecondOraclePair

/-! # The paired generator has its own instruction address -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Lambda Lambda.Henkin PRCode Encodable

private theorem agrees {p q : Pure} (g : Frame.Compiler p) (h : Frame.Compiler q)
    (e : g.code = h.code) :
    p.val (fun _ => Nat.pair 2 1) = q.val (fun _ => Nat.pair 2 1) := by
  let u := Nat.pair 1 (g.program.fuel (Nat.pair 2 1))
  have stopped : Frame.stopped (Nat.pair (Frame.indexNat g.code 2) u) ≠ 0 := by
    rw [show Frame.stopped (Nat.pair (Frame.indexNat g.code 2) u) = 1 from
      generator_total g 2 1]
    decide
  have a := generator_sound g 2 u stopped
  rw [e] at a stopped
  have b := generator_sound h 2 u stopped
  simpa only [u,Nat.unpair_pair] using a.symm.trans b

open Second.System

private theorem samples :
    Frame.pairedTerm.val (fun _ => Nat.pair 2 1) = encode ([(1,1)] : Internal.Jump.Trace) ∧
    Frame.stageTerm.val (fun _ => Nat.pair 2 1) = encode ([(0,1)] : Internal.Jump.Trace) := by
  have base := (Tables.valid_tests (onNaturals Set.univ).carrier).mp
    fun p m => (nat_valid Set.univ p).mpr (Tables.standard_tests p m)
  let C := full_base.model base
  let v := C.pair (C.pair (C.succ C.zero) C.zero) (C.succ C.zero)
  have tag : C.left (C.right (C.left v)) = C.zero := by
    unfold v
    rw [Frame.left_pair,Frame.right_pair]
    rfl
  rw [← nat_calc Set.univ,← nat_calc Set.univ]
  change C.calc (fun _ => v) Frame.pairedTerm = _ ∧ C.calc (fun _ => v) Frame.stageTerm = _
  rw [C.paired_value,show C.calc (fun _ => v) Frame.stageTerm = C.stageTrace v from
    Classical.choose_spec Frame.stage_uniform C v]
  simp only [Frame.pairedTrace,Frame.stageTrace,tag,ite_true]
  simp only [v,Frame.left_pair,Frame.right_pair]
  exact ⟨rfl,rfl⟩

theorem project_distinct : Frame.projector.code ≠ Frame.pairedMachine.code := by
  intro e
  have a := agrees Frame.projector Frame.pairedMachine e
  rw [samples.1] at a
  change encode ([(Nat.pair 2 1,1)] : Internal.Jump.Trace) = _ at a
  exact (by decide : ([(Nat.pair 2 1,1)] : Internal.Jump.Trace) ≠ [(1,1)]) (encode_injective a)

theorem stage_distinct : Frame.stageMachine.code ≠ Frame.pairedMachine.code := by
  intro e
  have a := agrees Frame.stageMachine Frame.pairedMachine e
  rw [samples.1,samples.2] at a
  exact (by decide : ([(0,1)] : Internal.Jump.Trace) ≠ [(1,1)]) (encode_injective a)

end Idempotent_Ultrafilters.Higher.Second.Bridge
