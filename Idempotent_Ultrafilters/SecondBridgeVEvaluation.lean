module

public import Idempotent_Ultrafilters.SecondBridgeVProtocol
import all Idempotent_Ultrafilters.ProgramStage

/-! # Paired-address queries in the program-generated frame -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Lambda Lambda.Henkin PRCode PRCode.Vocabulary

theorem paired_eval {C : Frame false} {M : Model C.Num}
    (h : vocabulary.Implements C.toCarrier M) (a : M.Arithmetic) (x : C.Num) :
    M.unary (indexed.diagonal Frame.pairedTerm) x = C.calc (fun _ => x) Frame.pairedTerm := by
  let D := indexed_ops.toWordOps.frame a
  have hd : indexed.Implements D.toCarrier M := indexed.numeric_impl M
  have d (n : ℕ) : D.numeral n = C.numeral n :=
    (hd.as_num ..).trans (h.as_num ..).symm
  rw [indexed.run_diagonal]
  change D.calc (fun _ => x) Frame.pairedTerm = _
  rw [D.paired_value,C.paired_value]
  simp only [Frame.pairedTrace,Frame.emit]
  classical
  repeat' apply compare_branch
  all_goals simp only [Frame.left,Frame.right,Frame.traceOne,Frame.queryAt,
    Frame.pair,Frame.tv,Frame.cell,Frame.refuse,Frame.traceTwo,Frame.put,
    Frame.oracle,Frame.trim,Frame.LT,Frame.traceEmpty,
    hd.as_left indexed_ops.toCore,h.as_left traceOps.toCore,
    hd.as_right indexed_ops.toCore,h.as_right traceOps.toCore,
    hd.as_pred indexed_ops.toCore,h.as_pred traceOps.toCore,hd.zero,h.zero,hd.succ,h.succ,d,
    hd.as_sub indexed_ops.toCore,h.as_sub traceOps.toCore,
    hd.as_pair indexed_ops.toCore,h.as_pair traceOps.toCore,
    hd.as_tv indexed_ops.toSyntaxOps,h.as_tv traceOps.toSyntaxOps,
    hd.as_write indexed_ops.toSyntaxOps,h.as_write traceOps.toSyntaxOps,
    hd.as_trim indexed_ops.toDomainOps,h.as_trim traceOps.toDomainOps,
    hd.as_traceTwo indexed_ops (b := 1) (.inr rfl),h.as_traceTwo traceOps (b := 1) (.inr rfl),
    hd.as_traceTwo indexed_ops (b := 0) (.inl rfl),h.as_traceTwo traceOps (b := 0) (.inl rfl),
    hd.as_traceOne indexed_ops (b := 1) (.inr rfl),h.as_traceOne traceOps (b := 1) (.inr rfl),
    hd.as_traceOne indexed_ops (b := 0) (.inl rfl),h.as_traceOne traceOps (b := 0) (.inl rfl)]

end Idempotent_Ultrafilters.Higher.Second.Bridge
