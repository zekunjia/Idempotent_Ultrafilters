module

public import Idempotent_Ultrafilters.ProgramProbe
public import Idempotent_Ultrafilters.ProgramDispatch

/-! # Numerical vocabulary for both compiled jump programs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

/-- Output zero on a zero input, and the second argument otherwise. -/
def gatePr : PRCode 2 := choose.at3 (.get 0) .zero (.get 1)

theorem Model.gate_eq {A : Type} (M : Model A) (x y : A) :
    M.binary gatePr x y = M.branch x M.zero y := by
  unfold binary gatePr
  rw [M.run_at3,M.run_get,M.run_zero,M.run_get]
  rfl

theorem std_gate : standard.binary gatePr = (fun x y : ℕ => if x = 0 then 0 else y) := by
  funext x y
  rw [standard.gate_eq]
  cases x with
  | zero => exact standard.branch_zero _ _
  | succ n => exact standard.branch_succ n _ _

open Lambda Lambda.Henkin

namespace Vocabulary

theorem std_address : standard.binary PRCode.indexNat = Frame.indexNat :=
  funext fun i => funext (std_indexNat i)

def indexed : Vocabulary where
  unary := traced1
  binary := indexNat :: traced2
  first := traced1_distinct
  second := by
    rw [List.map_cons,std_address,List.nodup_cons]
    exact ⟨indexNat_not_mem,traced2_distinct⟩

noncomputable def haltCode : PRCode 1 :=
  indexed.detect Frame.projector
    (indexed.detect Frame.stageMachine (indexed.oneCode Frame.stopped_pr))

noncomputable def readCode : PRCode 1 :=
  indexed.report Frame.projector haltCode
    (indexed.report Frame.stageMachine haltCode (indexed.oneCode Frame.output_pr))

theorem std_halt : standard.unary haltCode = Frame.stopped :=
  indexed.std_detect _ (indexed.std_detect _ (indexed.std_unary _))

theorem std_read : standard.unary readCode = Frame.output :=
  indexed.std_report _ std_halt (indexed.std_report _ std_halt (indexed.std_unary _))

/-- The four main probes agree with minimum, but the input (1,2) separates them. -/
private theorem gate_not_mem : standard.binary gatePr ∉ indexed.binary.map standard.binary := by
  change standard.binary gatePr ∉ (indexNat :: traced2).map standard.binary
  rw [List.map_cons,std_address,List.mem_cons,not_or]
  constructor
  · intro eq
    rw [std_gate] at eq
    have a : Frame.indexNat 1 0 = 0 := (congrFun (congrFun eq 1) 0).symm
    have b := indexNat_large 1 0
    rw [a] at b
    exact Nat.not_lt_zero _ b
  · intro h
    have hm : standard.minimum ∈ traced2.map standard.binary :=
      List.mem_map_of_mem (f := standard.binary) (show PRCode.min ∈ traced2 from
        traced_ops.toCore.two (by simp [core2]))
    have e : standard.binary gatePr = standard.minimum := by
      apply List.inj_on_of_nodup_map traced2_samples h hm
      simp only [sample2,std_gate,std_min]
      decide
    have bad := congrFun (congrFun e 1) 2
    rw [std_gate,std_min] at bad
    exact (by decide : (2 : ℕ) ≠ 1) bad

noncomputable def machines : Vocabulary where
  unary := haltCode :: readCode :: traced1
  binary := gatePr :: indexed.binary
  first := by
    rw [List.map_cons,List.map_cons,std_halt,std_read,List.nodup_cons,List.nodup_cons,
      List.mem_cons,not_or]
    exact ⟨⟨stopped_ne_output,stopped_not_mem⟩,output_not_mem,traced1_distinct⟩
  second := by
    rw [List.map_cons,List.nodup_cons]
    exact ⟨gate_not_mem,indexed.second⟩

theorem machines_gate (p : Primrec₂ fun x y : ℕ => if x = 0 then 0 else y) :
    machines.twoCode p = gatePr :=
  prescribed machines.second (List.mem_cons_self ..) std_gate _

theorem gate_value {A : Type} [DecidableEq A] {M : Model A} (a : M.Arithmetic)
    (p : Primrec₂ fun x y : ℕ => if x = 0 then 0 else y) (x y : A) :
    M.binary (machines.twoCode p) x y = if x = M.zero then M.zero else y := by
  rw [machines_gate,M.gate_eq]
  by_cases e : x = M.zero
  · rw [e,M.branch_zero,ite_eq_left rfl]
  · rw [a.branch_ne e,ite_eq_right e]

theorem traced_extend {V : Vocabulary} (u : traced1 ⊆ V.unary) (b : traced2 ⊆ V.binary) :
    V.TraceOps := by
  have s : V.SyntaxOps :=
    term_extend (fun _ h => u (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ h)))) (fun _ h => b (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ h))))
  exact ⟨⟨s,b traced_domain.clip⟩,fun _ m => u (traced_ops.readTrace m),
    fun _ m => b (traced_ops.writeTrace m)⟩

theorem indexed_ops : indexed.TraceOps :=
  traced_extend (fun _ m => m) (fun _ m => List.mem_cons_of_mem _ m)

theorem machines_ops : machines.TraceOps :=
  traced_extend (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
    (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))

private theorem select_more {α β : Type} {r : α → β} {x y : α} {v : List α}
    (n : (v.map r).Nodup) (m : ((x :: y :: v).map r).Nodup) {f : β}
    (q : ∃ z, r z = f) (h : r x ≠ f) (k : r y ≠ f) :
    select r (x :: y :: v) f q = select r v f q := by
  by_cases e : ∃ z ∈ v, r z = f
  · obtain ⟨z,w,u⟩ := e
    rw [prescribed n w u,prescribed m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ w)) u]
  have t : ¬∃ z ∈ x :: y :: v, r z = f := by
    rintro ⟨z,mz,a⟩
    rw [List.mem_cons,List.mem_cons] at mz
    rcases mz with rfl|rfl|b
    · exact h a
    · exact k a
    · exact e ⟨z,b,a⟩
  rw [select,select,dite_eq_right t,dite_eq_right e]

theorem fuel_unchanged {p : Pure} (g : Frame.Compiler p) :
    machines.oneCode g.program.pr = indexed.oneCode g.program.pr := by
  apply select_more traced1_distinct machines.first
  · rw [std_halt]
    exact fun e => generator_positive g ((congrFun e 0).symm.trans (congrArg (fun t => t.2.1) probe_stopped))
  · rw [std_read]
    exact fun e => generator_positive g ((congrFun e 0).symm.trans (congrArg (fun t => t.2.1) probe_output))

end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
