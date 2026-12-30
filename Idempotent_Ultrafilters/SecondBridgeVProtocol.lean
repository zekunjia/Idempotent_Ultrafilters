module

public import Idempotent_Ultrafilters.SecondBridgeVSeparation
import all Idempotent_Ultrafilters.ProgramMachines

/-! # A finite vocabulary with three independently decoded generator instructions

The two bounded machine operators are still the same functions on the
standard numbers. At a paired address both route through the paired
generator; the two older generators retain their own routes.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Lambda Lambda.Henkin PRCode PRCode.Vocabulary

noncomputable def flags : PRCode 1 :=
  indexed.detect Frame.pairedMachine haltCode

noncomputable def outputs : PRCode 1 :=
  indexed.report Frame.pairedMachine flags
    (indexed.report Frame.projector flags
      (indexed.report Frame.stageMachine flags (indexed.oneCode Frame.output_pr)))

theorem std_flags : standard.unary flags = Frame.stopped :=
  indexed.std_detect _ std_halt

theorem std_outputs : standard.unary outputs = Frame.output :=
  indexed.std_report _ std_flags <| indexed.std_report _ std_flags <|
    indexed.std_report _ std_flags (indexed.std_unary _)

noncomputable def vocabulary : Vocabulary where
  unary := flags :: outputs :: traced1
  binary := machines.binary
  first := by
    rw [List.map_cons,List.map_cons,std_flags,std_outputs,List.nodup_cons,List.nodup_cons,
      List.mem_cons,not_or]
    exact ⟨⟨stopped_ne_output,stopped_not_mem⟩,output_not_mem,traced1_distinct⟩
  second := machines.second

theorem traceOps : vocabulary.TraceOps :=
  traced_extend (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
    (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))

theorem fuel {p : Pure} (g : Frame.Compiler p) :
    vocabulary.oneCode g.program.pr = indexed.oneCode g.program.pr := by
  apply select_more traced1_distinct vocabulary.first
  · rw [std_flags]
    exact fun e => generator_positive g
      ((congrFun e 0).symm.trans (congrArg (fun t => t.2.1) probe_stopped))
  · rw [std_outputs]
    exact fun e => generator_positive g
      ((congrFun e 0).symm.trans (congrArg (fun t => t.2.1) probe_output))

variable {C : Carrier} {M : Model C.Num} (h : vocabulary.Implements C M)
include h

theorem impl_index : C.binary Frame.indexNat_pr = M.indexNat :=
  h.use2 _ (x := indexNat) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) std_address

theorem impl_flag : C.unary Frame.stopped_pr = M.unary flags :=
  h.use1 _ (List.mem_cons_self ..) std_flags

theorem impl_value : C.unary Frame.output_pr = M.unary outputs :=
  h.use1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) std_outputs

end Idempotent_Ultrafilters.Higher.Second.Bridge
