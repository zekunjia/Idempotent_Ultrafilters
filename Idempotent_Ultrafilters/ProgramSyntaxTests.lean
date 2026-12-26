module

public import Idempotent_Ultrafilters.ProgramWordTests
public import Idempotent_Ultrafilters.ProgramTermSyntax
public import Idempotent_Ultrafilters.ProgramDistinctWrite
public import Idempotent_Ultrafilters.NumericalTableSat

/-! # Derivation of the syntax and assignment tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda Lambda.Henkin Internal

namespace Vocabulary

structure SyntaxOps (V : Vocabulary) : Prop extends V.WordOps where
  constructors : [tvar,tsucc] ⊆ V.unary
  operations : [tv,tadd,tmul,write] ⊆ V.binary

namespace Implements

variable {V : Vocabulary} {C : Carrier} {M : Model C.Num} (h : V.Implements C M)

include h in
theorem as_num (u : ℕ → C.Num) (n : ℕ) :
    C.calc u (.num n) = M.num n := by
  induction n with
  | zero => exact h.zero
  | succ i ih => exact (congrFun h.succ (C.calc u (.num i))).trans (congrArg M.succ ih)

variable (k : V.SyntaxOps)
include h k

theorem as_tvar : C.unary SatLang.var_pr = M.tvar :=
  h.use1 _ (x := PRCode.tvar) (k.constructors (by simp))
    (funext std_tvar)

theorem as_tsucc : C.unary SatLang.succ_pr = M.tsucc :=
  h.use1 _ (x := PRCode.tsucc) (k.constructors (by simp))
    (funext std_tsucc)

theorem as_tv : C.binary SatLang.termVal_pr = M.tv :=
  h.use2 _ (x := PRCode.tv) (k.operations (by simp))
    (funext fun a => funext (std_tv a))

theorem as_tadd : C.binary SatLang.add_pr = M.tadd :=
  h.use2 _ (x := PRCode.tadd) (k.operations (by simp))
    (funext fun a => funext (std_tadd a))

theorem as_tmul : C.binary SatLang.mul_pr = M.tmul :=
  h.use2 _ (x := PRCode.tmul) (k.operations (by simp))
    (funext fun a => funext (std_tmul a))

theorem as_write : C.binary Frame.writePr = M.write :=
  h.use2 _ (x := PRCode.write) (k.operations (by simp))
    (funext fun a => funext (std_write a))

open Tables

theorem syntax_tests (a : M.Arithmetic) : Tables.Syntax C := by
  apply (valid_syntaxTests C).mp
  simp only [syntaxTests,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,writeEqTest,writeNeTest,variableEqTest,zeroEqTest,successorEqTest,sumEqTest,
    productEqTest,pairGraphTest,Tables.entry,Tables.put,Tables.eval,Tables.mul,Tables.add,
    Tables.pair,Pure.pair,Tables.x,Tables.y,Tables.z,Tables.w,Tables.O,Tables.s,
    Tables.lt,Tables.le,Tables.is0,Tables.sub,FiniteTest.Valid,FiniteTest.holds,
    FiniteTest.withValues,Carrier.calc,FiniteTest.args,h.zero,h.succ,h.as_num,
    h.as_write k,h.as_entry k.toHistoryOps,h.as_pair k.toCore,h.as_tv k,h.as_tvar k,
    h.as_tsucc k,h.as_tadd k,h.as_tmul k,h.as_add k.toCore,h.as_mul k.toCore,h.as_sub k.toCore,
    a.write_pair,M.tvar_eq,M.tsucc_eq,M.tadd_eq,M.tmul_eq]
  refine ⟨fun x i y _ => a.hist_eq x i y,fun x i y _ => a.hist_ne x i y,
    fun x i _ _ => a.tv_var x i,fun s _ _ _ => a.tv_num_zero s,
    fun s i _ _ => a.tv_succ s i,fun s i j _ => a.tv_add s i j,
    fun s i j _ => a.tv_mul s i j,?_⟩
  intro i j r _
  by_cases b : M.Lt i j
  · rw [a.pair_lt b]
    unfold Model.Lt Model.Le at b
    tauto
  · have e : M.Le j i := not_not.mp b
    rw [a.pair_ge e]
    unfold Model.Le at e
    tauto

end Implements
end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
