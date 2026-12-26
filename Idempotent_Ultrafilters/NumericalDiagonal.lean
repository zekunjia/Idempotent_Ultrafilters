module

public import Idempotent_Ultrafilters.NumericalEmitUniform
public import Idempotent_Ultrafilters.NumericalGenerator

/-! # An indexed program for all stages of satisfaction -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {C : Frame indexed} {Γ Δ Θ : Ctx} {σ τ : Ty}

open scoped Classical
open Internal.Jump.Verification

variable (C)

/-- The code c is passed to the program as part of its data, so the
instruction for the preceding stage can be formed by specialization. -/
def atStage (c r z : C.Num) :=
  C.binary indexNat_pr c (C.pair c (C.pair r z))

noncomputable def stageTrace (v : C.Num) :=
  let c := C.left (C.left v)
  let r := C.left (C.right (C.left v))
  let z := C.right (C.right (C.left v))
  if r = C.zero then C.traceOne (C.right z) 1
  else C.emit (C.atStage c (C.unary Primrec.pred r)) z (C.right v)

theorem stage_uniform : Uniform fun D => D.stageTrace := by
  have c := Uniform.input.left.left
  have r := Uniform.input.left.right.left
  have z := Uniform.input.left.right.right
  exact r.branch (z.right.one 1) (Uniform.emit
    (loc := fun D v => D.atStage (D.left (D.left v))
      (D.unary Primrec.pred (D.left (D.right (D.left v)))))
    (fun p => c.binary (c.pair ((r.unary Primrec.pred).pair p)) indexNat_pr)
      z Uniform.input.right)

noncomputable def stageTerm := Classical.choose stage_uniform

noncomputable def stageMachine := compileTrace stageTerm
noncomputable def projector := compileTrace (.prim (traceOne_pr 1) (.var 0))

noncomputable def jumpTests : List FiniteTest :=
  projector.program.tests ++ stageMachine.program.tests

theorem standard_jumpTests : ∀ p ∈ jumpTests, FiniteTest.Standard p := by
  rw [jumpTests,List.forall_mem_append]
  exact ⟨projector.program.standard,stageMachine.program.standard⟩

class JumpLaws : Prop where
  checks : ∀ p ∈ jumpTests, FiniteTest.Valid C.toCarrier p

instance (D : Frame) : D.JumpLaws where
  checks := by
    rw [jumpTests,List.forall_mem_append]
    exact ⟨projector.program.indexed_valid D,stageMachine.program.indexed_valid D⟩

theorem jumpLaws_of_tests (h : ∀ p ∈ jumpTests, FiniteTest.Valid C.toCarrier p) :
    C.JumpLaws := ⟨h⟩

theorem stage_program [h : C.JumpLaws] (Y : C.Num → Prop) (r z : C.Num) :
    C.jump Y step (C.atStage (C.numeral stageMachine.code) r z) ↔
      ∃ w, C.jump Y traceTest (C.stageTrace
        (C.pair (C.pair (C.numeral stageMachine.code) (C.pair r z)) w)) := by
  have e := (List.forall_mem_append.mp h.checks).2
  refine (stageMachine.generate C e Y _).trans (exists_congr fun w => ?_)
  have k (n : C.Num) : C.calc (fun _ => n) stageTerm = C.stageTrace n :=
    Classical.choose_spec stage_uniform C n
  rw [k]

variable [C.ShortTraces]

theorem stage_base (Y : C.Num → Prop) (c z : C.Num) :
    (∃ w, C.jump Y traceTest (C.stageTrace (C.pair (C.pair c (C.pair C.zero z)) w))) ↔
      Y (C.right z) := by
  have : Nonempty C.Num := ⟨C.zero⟩
  simp [stageTrace,trace_one_yes]

theorem stage_succ (Y : C.Num → Prop) (c r z : C.Num) :
    (∃ w, C.jump Y traceTest (C.stageTrace (C.pair (C.pair c (C.pair (C.succ r) z)) w))) ↔
      C.update.eval (Y ∘ C.atStage c r) z := by
  have d : C.unary Primrec.pred (C.succ r) = r := by
    cases indexed
    · exact (C.localRules rfl).predecessor r C.zero C.zero C.zero
    exact C.arith (.prim Primrec.pred (.succ (.var 0))) (.var 0) (fun _ => rfl) (fun _ => r)
  simp only [stageTrace,left_pair,right_pair,ite_eq_right (C.succ_ne_zero r),d,emit_iff]

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
