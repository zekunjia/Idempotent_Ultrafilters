module

public import Idempotent_Ultrafilters.ProgramCoreVocabulary
public import Idempotent_Ultrafilters.ProgramArithmeticHistoryStd

/-! # Internal random access to an updated history -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda Lambda.Henkin

namespace Vocabulary

def history2 : List (PRCode 2) := [entry,put]

structure HistoryOps (V : Vocabulary) : Prop extends V.Core where
  history : history2 ⊆ V.binary

namespace Implements

variable {V : Vocabulary} {C : Carrier} {M : Model C.Num} (h : V.Implements C M)
    (k : V.HistoryOps)

include h k

theorem as_entry : C.binary History.entry_pr = M.entry :=
  h.use2 _ (x := PRCode.entry) (k.history (by simp [history2]))
    (funext fun x => funext (std_entry x))

theorem as_put : C.binary History.put_pr = M.put :=
  h.use2 _ (x := PRCode.put) (k.history (by simp [history2]))
    (funext fun x => funext (std_put x))

theorem history_tests (a : M.Arithmetic) :
    FiniteTest.Valid C Tables.histEqTest ∧ FiniteTest.Valid C Tables.histNeTest := by
  simp only [Tables.histEqTest,Tables.histNeTest,Tables.entry,Tables.save, Tables.pair,
    Pure.pair,Tables.x,Tables.y,Tables.z,Tables.w,FiniteTest.Valid,FiniteTest.holds,
    FiniteTest.withValues,Carrier.calc,FiniteTest.args,h.as_pair k.toCore,h.as_entry k,h.as_put k]
  exact ⟨fun x i y _ => a.hist_eq x i y,fun x i y _ => a.hist_ne x i y⟩

theorem first_tests (a : M.Arithmetic) :
    ∀ p ∈ Tables.tests.take 24, FiniteTest.Valid C p := by
  change ∀ p ∈ Tables.tests.take 22 ++ [Tables.histEqTest,Tables.histNeTest],
    FiniteTest.Valid C p
  rw [List.forall_mem_append]
  refine ⟨h.basic_tests k.toCore a,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact h.history_tests k a

end Implements
end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
