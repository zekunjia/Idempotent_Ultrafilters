module

public import Idempotent_Ultrafilters.ProgramDistinctTrace
public import Idempotent_Ultrafilters.NumericalGeneratorCore
public import Idempotent_Ultrafilters.ProgramIndexStd

/-! # Separating bounded machine operators from the trace vocabulary -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Vocabulary

open Denumerable Internal.Jump Lambda.Henkin Frame
open Nat.Partrec (Code)

private theorem probe_runs : Verification.run 0 = none ∧ Verification.run 1 = some 0 ∧
    Verification.run 2 = none ∧ Verification.run 3 = none ∧ Verification.run 5 = none ∧
    Verification.run 56 = none := by
  have z : ofNat Code 0 = Code.zero := ofNat_encode Code.zero
  have s : ofNat Code 1 = Code.succ := ofNat_encode Code.succ
  simp only [Verification.run,split0,split1,split2,split3,
    show (5 : ℕ).unpair = (1,2) from Nat.unpair_pair 1 2,
    show (56 : ℕ).unpair = (7,0) from Nat.unpair_pair 7 0,z,s,Code.evaln]
  decide

theorem probe_stopped : probeTrace stopped = ([0,1,0],0,0) := by
  obtain ⟨a,b,c,d,e,_⟩ := probe_runs
  simp only [probeTrace,sample1,stopped,a,b,c,d,e]
  decide

theorem probe_output : probeTrace output = ([0,0,0],0,0) := by
  obtain ⟨a,b,c,d,e,_⟩ := probe_runs
  simp only [probeTrace,sample1,output,a,b,c,d,e]
  rfl

theorem stopped_ne_output : stopped ≠ output := by
  intro h
  have q := congrArg probeTrace h
  rw [probe_stopped,probe_output] at q
  contradiction

theorem stopped_not_mem : stopped ∉ traced1.map standard.unary := by
  intro h
  have q := List.mem_map_of_mem (f := probeTrace) h
  rw [probe_stopped,traced1,List.map_append,List.map_append,probeJoint,probeTraces] at q
  revert q
  decide

private theorem output_ne_key : output ≠ standard.traceKey := by
  intro h
  have t7 : ofNat Trace 7 = [(1,0)] := ofNat_encode ([(1,0)] : Trace)
  have e := congrFun h 56
  rw [output,probe_runs.2.2.2.2.2,std_traceKey,Verification.entry,
    show (56 : ℕ).unpair = (7,0) from Nat.unpair_pair 7 0,t7] at e
  exact (by decide : (0 : ℕ) ≠ 1) e

theorem output_not_mem : output ∉ traced1.map standard.unary := by
  intro h
  have nd : ((traced1.map standard.unary).map probeTrace).Nodup := by
    rw [traced1,List.map_append,List.map_append,probeJoint,probeTraces]
    decide
  have hk : standard.traceKey ∈ traced1.map standard.unary := by
    rw [traced1,List.map_append]
    exact List.mem_append_right _ (List.mem_map_of_mem (f := standard.unary)
      (show PRCode.traceKey ∈ traces1 from by simp [traces1]))
  apply output_ne_key
  apply List.inj_on_of_nodup_map nd h hk
  rw [probe_output]
  exact (congrArg (fun l => l[2]?) probeTraces |>.symm |> Option.some.inj)

theorem traced2_bound {f : ℕ → ℕ → ℕ} (h : f ∈ traced2.map standard.binary) : f 1 0 ≤ 22 := by
  have b : ∀ l ∈ (traced2.map standard.binary).map sample2, (l[3]?).getD 0 ≤ 22 := by
    have d : (([child].map standard.binary).map sample2) = [[13,37,15,3]] :=
      congrArg (fun x => [x]) sample_child
    simp only [traced2,joint2,tree2,term2,List.map_append,sample_core2,sample_history2,
      sample_word2,sample_symbols2,d,sample_trim,sample_traces2]
    decide
  exact b _ (List.mem_map_of_mem (f := sample2) h)

theorem indexNat_not_mem : Frame.indexNat ∉ traced2.map standard.binary :=
  fun h => (Nat.not_lt_of_le (traced2_bound h))
    (Nat.lt_trans (show 22 < 1000 from by decide) (indexNat_large 1 0))

end Idempotent_Ultrafilters.Higher.PRCode.Vocabulary
