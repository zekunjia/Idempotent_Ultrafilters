module

public import Idempotent_Ultrafilters.ProgramJoint
public import Idempotent_Ultrafilters.ProgramTraceTests

/-! # Simultaneous numerical vocabulary including short traces

The original positive probes do not distinguish entries outside the
range of a trace from some constant answers.  Two extra addresses
query the empty trace and the singleton with first entry (0,0).
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Vocabulary

open Denumerable Internal.Jump Lambda.Henkin

def probeTrace (f : ℕ → ℕ) := (sample1 f, f 0, f 2)

theorem probeJoint : (joint1.map standard.unary).map probeTrace =
    [([4,2,6],1,3),([2,0,4],0,1),([0,0,0],1,0),([1,1,1],0,1),([1,0,1],0,1),
     ([1,1,2],0,0),([2,1,2],0,1),([9,1,25],0,4),([11,7,27],6,8),([2,1,1],0,1),
     ([3,2,5],0,1)] := by
  let extra (f : ℕ → ℕ) := (f 0, f 2)
  have zip (l : List (ℕ → ℕ)) :
      l.map probeTrace = List.zip (l.map sample1) (l.map extra) := by
    induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons,ih,List.map_cons,List.map_cons]; rfl
  have aux : (joint1.map standard.unary).map extra =
      [(1,3),(0,1),(1,0),(0,1),(0,1),(0,0),(0,1),(0,4),(6,8),(0,1),(0,1)] := by
    change [extra Nat.succ,extra standard.previous,extra standard.bar,extra standard.sign,
      extra standard.left,extra standard.right,extra standard.len,extra standard.tvar,
      extra standard.tsucc,extra standard.depth,extra standard.mix] = _
    have dz : standard.depth 0 = 0 := standard_arithmetic.depth_zero
    have dt : standard.depth 2 = 1 := by
      change standard.depth (FixedTree.child 0 1) = _
      rw [std_depth,Frame.VarTree.depth_child,← std_depth,dz]
    simp only [extra,std_previous,std_bar,std_sign,std_left,std_right,split0,split2,
      std_len,std_tvar,std_tsucc,dz,dt,std_mix]
    decide
  rw [zip,sample_joint1,aux]
  rfl

def traces1 := [markRange,markYes,traceKey,traceOne 0,traceOne 1]
def traces2 := [traceTwo 0 1,traceTwo 1 1]

theorem probeTraces : (traces1.map standard.unary).map probeTrace =
    [([1,1,1],1,0),([1,1,1],1,1),([0,0,0],0,0),
     ([157,7,931],1,43),([183,13,993],3,57)] := by
  change [probeTrace standard.markRange,probeTrace standard.markYes,probeTrace standard.traceKey,
    probeTrace (standard.traceOne 0),probeTrace (standard.traceOne 1)] = _
  have t0 : ofNat Trace 0 = [] := ofNat_encode ([] : Trace)
  have t1 : ofNat Trace 1 = [(0,0)] := ofNat_encode ([(0,0)] : Trace)
  simp only [probeTrace,sample1,std_markRange,std_markYes,std_traceKey,std_traceOne,
    Frame.markRange,Frame.markYes,Verification.entry,split0,split1,split2,split3,
    show (5 : ℕ).unpair = (1,2) from Nat.unpair_pair 1 2,t0,t1]
  decide

theorem sample_traces2 : (traces2.map standard.binary).map sample2 =
    [[160,3583450,3262,12],[186,3583451,3263,16]] := by
  change [sample2 (standard.traceTwo 0 1),sample2 (standard.traceTwo 1 1)] = _
  simp only [sample2,std_traceTwo]
  decide

def traced1 := joint1 ++ traces1
def traced2 := joint2 ++ traces2

theorem traced1_distinct : (traced1.map standard.unary).Nodup := by
  apply List.Nodup.of_map probeTrace
  rw [traced1,List.map_append,List.map_append,probeJoint,probeTraces]
  decide

theorem traced2_samples : ((traced2.map standard.binary).map sample2).Nodup := by
  have d : (([child].map standard.binary).map sample2) = [[13,37,15,3]] :=
    congrArg (fun x => [x]) sample_child
  simp only [traced2,joint2,tree2,term2,List.map_append,sample_core2,sample_history2,
    sample_word2,sample_symbols2,d,sample_trim,sample_traces2]
  decide

theorem traced2_distinct : (traced2.map standard.binary).Nodup :=
  List.Nodup.of_map sample2 traced2_samples

def traced : Vocabulary := ⟨traced1,traced2,traced1_distinct,traced2_distinct⟩

theorem traced_syntax : traced.SyntaxOps :=
  term_extend (fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
    (fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))

theorem traced_domain : traced.DomainOps :=
  ⟨traced_syntax,List.mem_append_left _ joint_query.clip⟩

theorem traced_ops : traced.TraceOps :=
  ⟨traced_domain,fun _ h => List.mem_append_right _ h,fun _ h => List.mem_append_right _ h⟩

theorem traced_query : traced.QueryOps := ⟨traced_domain,List.mem_append_left _ joint_query.joint⟩

theorem traced_tree : traced.TreeOps :=
  ⟨traced_syntax,List.mem_append_left _ joint_tree.depth,List.mem_append_left _ joint_tree.child⟩

end Idempotent_Ultrafilters.Higher.PRCode.Vocabulary
