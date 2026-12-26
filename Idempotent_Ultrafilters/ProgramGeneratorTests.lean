module

public import Idempotent_Ultrafilters.ProgramMachines

/-! # Uniform discharge of the totality and output tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda Lambda.Henkin

namespace Vocabulary

variable {C : Carrier} {M : Model C.Num} {p : Pure} (g : Frame.Compiler p)
variable (h : machines.Implements C M) (a : M.Arithmetic)

theorem Implements.evaluate {V : Vocabulary} (i : V.Implements C M)
    (x : ℕ → C.Num) (r : Pure) :
    (V.numeric M).calc x r = C.calc x r := by
  induction r with
  | var => rfl
  | zero => exact i.zero.symm
  | succ _ ih => simp only [Carrier.calc,ih,i.succ]
  | prim _ _ ih => simp only [Carrier.calc,ih,i.unary]
  | bin _ _ _ ih jh => simp only [Carrier.calc,ih,jh,i.binary]

theorem evaluate_subst (D : Carrier) (r : Pure) (t : ℕ → Pure) (x : ℕ → D.Num) :
    D.calc x (r.subst t) = D.calc (fun i => D.calc x (t i)) r := by
  induction r <;> simp only [Pure.subst,Carrier.calc, *]

include h

theorem Implements.machine_index : C.binary Frame.indexNat_pr = M.indexNat :=
  h.use2 _ (x := indexNat) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) std_address

theorem Implements.machine_flag : C.unary Frame.stopped_pr = M.unary haltCode :=
  h.use1 _ (List.mem_cons_self ..) std_halt

theorem Implements.machine_value : C.unary Frame.output_pr = M.unary readCode :=
  h.use1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) std_read

include a

theorem Implements.generator_tests
    (raw : PRCode 1)
    (halting : ∀ i u, M.unary haltCode (M.pair (M.indexNat (M.num g.code) i) u) =
      M.binary (enough (indexed.oneCode g.program.pr) raw)
        i (M.pair (M.indexNat (M.num g.code) i) u))
    (value : ∀ i u, M.unary readCode (M.pair (M.indexNat (M.num g.code) i) u) =
      M.binary (answer haltCode (indexed.diagonal p)) i (M.pair (M.indexNat (M.num g.code) i) u))
    (expr : ∀ i, M.unary (indexed.diagonal p) i = C.calc (fun _ => i) p) :
    ∀ t ∈ g.program.tests, FiniteTest.Valid C t := by
  simp only [Frame.TraceGenerator.tests,List.forall_mem_cons]
  refine ⟨?_,?_,List.forall_mem_nil _⟩
  · intro i w k l
    simp only [Frame.TraceGenerator.total,Tables.nz,Tables.is0,Tables.O,FiniteTest.holds,
      FiniteTest.withValues,Tables.x,Tables.y,Pure.pair,evaluate_subst,g.specialized,
      Carrier.calc,FiniteTest.args,h.zero,h.machine_flag,h.machine_index,h.as_num,
      h.as_pair machines_ops.toCore,h.unary g.program.pr,fuel_unchanged]
    rw [halting,a.enough_eq,a.left_pair,a.right_pair,ite_eq_left rfl]
    exact a.one_ne_zero
  · intro i u k l
    simp only [Frame.TraceGenerator.sound,Tables.nz,Tables.is0,Tables.O,FiniteTest.holds,
      FiniteTest.withValues,Tables.x,Tables.y,Tables.fst,Pure.pair,evaluate_subst,g.specialized,
      Carrier.calc,FiniteTest.args,h.zero,h.machine_flag,h.machine_index,h.machine_value,h.as_num,
      h.as_pair machines_ops.toCore,h.as_left machines_ops.toCore]
    intro s
    rw [value,a.answer_eq,ite_eq_right s,expr]

end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
