module

public import Idempotent_Ultrafilters.SecondBridgeRoutes

/-! # Reading satisfaction rows from the zero-input list tower -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Lambda Lambda.Henkin Internal.Jump.Verification
open PRCode (Model)

variable {S : System} {M : Model S.Num} (s : S.Base) (b : Tables.Base S.carrier)
  (h : Sound S M)
include h

theorem Sound.frm_num (n : ℕ) : (s.model b).numeral n = M.num n := by
  induction n with
  | zero => exact h.zero
  | succ k ih => exact (congrFun h.succ _).trans (congrArg M.succ ih)

theorem Sound.frm_index :
    (s.model b).binary Frame.indexNat_pr = M.indexNat := h.index

variable [(s.model b).ShortTraces] [law : (s.model b).JumpLaws]

theorem zero_program (Y : S.Num → Prop) (a : S.Num) :
    route s b M atZero Y ((s.model b).binary Frame.indexNat_pr
      ((s.model b).numeral (asList Frame.projector.code)) a) ↔
      ∃ w, Y ((s.model b).pair a w) := by
  unfold route
  erw [zero_route,h.frm_index s b,h.frm_num s b,to_project h.arith,
    ← h.frm_num s b,← h.frm_index s b]
  exact (Frame.projector.generate (s.model b) (List.forall_mem_append.mp law.checks).1 Y a).trans <|
    exists_congr fun w => (s.model b).trace_one_yes Y _

omit [(s.model b).ShortTraces] in
theorem zero_stage (Y : S.Num → Prop) (a : S.Num) :
    route s b M atZero Y ((s.model b).binary Frame.indexNat_pr
      ((s.model b).numeral (asList Frame.stageMachine.code)) a) ↔
      ∃ w, (s.model b).jump Y traceTest ((s.model b).stageTrace ((s.model b).pair a w)) := by
  unfold route
  erw [zero_route,h.frm_index s b,h.frm_num s b,to_stage h.arith,
    ← h.frm_num s b,← h.frm_index s b]
  refine (Frame.stageMachine.generate (s.model b) (List.forall_mem_append.mp law.checks).2
    Y a).trans (exists_congr fun w => ?_)
  rw [show (s.model b).calc (fun _ => (s.model b).pair a w) Frame.stageTerm = _
    from Classical.choose_spec Frame.stage_uniform (s.model b) ((s.model b).pair a w)]

noncomputable def zeroAccess : (s.model b).Access (route s b M atZero) where
  project := (s.model b).binary Frame.indexNat_pr
    ((s.model b).numeral (asList Frame.projector.code))
  stage := (s.model b).atStage ((s.model b).numeral (asList Frame.stageMachine.code))
  first := (Frame.Poly.const _).binary Frame.indexNat_pr Frame.Poly.last
  later := (Frame.Poly.const _).binary Frame.indexNat_pr
    ((Frame.Poly.const _).pair (Frame.Poly.last.wk.pair Frame.Poly.last))
  projects := zero_program s b h
  initial Y z := (zero_stage s b h Y _).trans <| (s.model b).stage_base Y _ z
  advance Y r z := (zero_stage s b h Y _).trans <| (s.model b).stage_succ Y _ r z

end Idempotent_Ultrafilters.Higher.Second.Bridge
