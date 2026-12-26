module

public import Idempotent_Ultrafilters.ProgramDomainTests
public import Idempotent_Ultrafilters.ProgramTraceStd

/-! # The five short-trace tests follow from the list programs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Vocabulary

open Lambda Lambda.Henkin Internal.Jump

structure TraceOps (V : Vocabulary) : Prop extends V.DomainOps where
  readTrace : [markRange,markYes,traceKey,traceOne 0,traceOne 1] ⊆ V.unary
  writeTrace : [traceTwo 0 1,traceTwo 1 1] ⊆ V.binary

namespace Implements

variable {V : Vocabulary} {C : Carrier} {M : Model C.Num} (h : V.Implements C M)
  (k : V.TraceOps)
include h k

theorem as_markRange : C.unary Frame.markRange_pr = M.markRange :=
  h.use1 _ (x := PRCode.markRange) (k.readTrace (by simp)) (funext std_markRange)

theorem as_markYes : C.unary Frame.markYes_pr = M.markYes :=
  h.use1 _ (x := PRCode.markYes) (k.readTrace (by simp)) (funext std_markYes)

theorem as_traceKey : C.unary Frame.traceKey_pr = M.traceKey :=
  h.use1 _ (x := PRCode.traceKey) (k.readTrace (by simp)) (funext std_traceKey)

theorem as_traceOne {b : ℕ} (hb : b = 0 ∨ b = 1) : C.unary (Frame.traceOne_pr b) = M.traceOne b :=
  h.use1 _ (x := PRCode.traceOne b) (k.readTrace (by rcases hb with rfl|rfl <;> simp))
    (funext (std_traceOne b))

theorem as_traceTwo {b : ℕ} (hb : b = 0 ∨ b = 1) :
    C.binary (Frame.traceTwo_pr b 1) = M.traceTwo b 1 :=
  h.use2 _ (x := PRCode.traceTwo b 1) (k.writeTrace (by rcases hb with rfl|rfl <;> simp))
    (funext fun i => funext (std_traceTwo b 1 i))

open Frame.Short

private theorem trace_none (a : M.Arithmetic) : FiniteTest.Valid C Frame.Short.none := by
  intro i j l m
  simp only [Frame.Short.none,inside,Tables.is0,Tables.O,Tables.z,Pure.pair,
    FiniteTest.holds,FiniteTest.withValues,Carrier.calc,FiniteTest.args,h.zero,h.as_num,
    h.as_pair k.toCore,h.as_markRange k]
  change ¬ M.markRange (M.pair M.zero l) = M.zero
  rw [a.markRange_pair,a.history_lists.length_zero a]
  exact fun r => r (a.zero_le _)

private theorem trace_single (a : M.Arithmetic) {b : ℕ} (hb : b = 0 ∨ b = 1) :
    FiniteTest.Valid C (single b) := by
  intro i j l m
  simp only [single,inside,slot,Tables.is0,Tables.O,Tables.one,Tables.s,Tables.x,Tables.z,
    Pure.pair,FiniteTest.holds,FiniteTest.withValues,Carrier.calc,FiniteTest.args,h.zero,h.succ,
    h.as_num,h.as_pair k.toCore,h.as_markRange k,h.as_markYes k,h.as_traceKey k,h.as_traceOne k hb]
  rw [M.traceOne_eq]
  refine ⟨?_,a.traceSlot (a.traceHead ..)⟩
  rw [a.markRange_pair,a.history_lists.length_push a trivial,a.history_lists.length_zero a,
    a.lt_succ_iff,a.le_zero_iff]

private theorem trace_double (a : M.Arithmetic) {b : ℕ} (hb : b = 0 ∨ b = 1) :
    FiniteTest.Valid C (double b) := by
  intro i j l m
  simp only [double,inside,slot,Tables.is0,Tables.O,Tables.one,Tables.s,Tables.x,Tables.y,
    Tables.z,Pure.pair,FiniteTest.holds,FiniteTest.withValues,Carrier.calc,FiniteTest.args,h.zero,
    h.succ,h.as_num,h.as_pair k.toCore,h.as_markRange k,h.as_markYes k,h.as_traceKey k,
    h.as_traceTwo k hb]
  rw [M.traceTwo_eq,M.traceOne_eq]
  refine ⟨?_,a.traceSlot (a.traceHead ..),a.traceSlot ?_⟩
  · rw [a.markRange_pair,a.history_lists.length_push a trivial,
      a.history_lists.length_push a trivial,a.history_lists.length_zero a,a.lt_succ_iff]
    refine ⟨fun e => (a.split e).imp ((a.le_zero_iff _).mp) id,?_⟩
    rintro (rfl|rfl)
    · exact a.zero_le _
    · exact a.le_self _
  · change M.read history _ (M.succ M.zero) = _
    rw [a.history_lists.read_push a trivial]
    exact a.traceHead ..

theorem trace_tests (a : M.Arithmetic) :
    ∀ p ∈ Frame.traceTests, FiniteTest.Valid C p := by
  simp only [Frame.traceTests,List.forall_mem_cons]
  exact ⟨h.trace_none k a,h.trace_single k a (.inl rfl),h.trace_single k a (.inr rfl),
    h.trace_double k a (.inl rfl),h.trace_double k a (.inr rfl),List.forall_mem_nil _⟩

end Implements
end Idempotent_Ultrafilters.Higher.PRCode.Vocabulary
