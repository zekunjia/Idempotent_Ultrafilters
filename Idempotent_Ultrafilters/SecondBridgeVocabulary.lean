module

public import Idempotent_Ultrafilters.SecondBridgeVEvaluation

/-! # The ordinary and paired instruction tests from a single program library -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Lambda Lambda.Henkin PRCode PRCode.Vocabulary

variable {C : Carrier} {M : Model C.Num} (h : vocabulary.Implements C M) (a : M.Arithmetic)
include h a

private theorem check {p : Pure} (g : Frame.Compiler p) (raw : PRCode 1)
    (halting : ∀ i u, M.unary flags (M.pair (M.indexNat (M.num g.code) i) u) =
      M.binary (enough (indexed.oneCode g.program.pr) raw)
        i (M.pair (M.indexNat (M.num g.code) i) u))
    (value : ∀ i u, M.unary outputs (M.pair (M.indexNat (M.num g.code) i) u) =
      M.binary (answer flags (indexed.diagonal p)) i (M.pair (M.indexNat (M.num g.code) i) u))
    (expr : ∀ i, M.unary (indexed.diagonal p) i = C.calc (fun _ => i) p) :
    ∀ t ∈ g.program.tests, FiniteTest.Valid C t := by
  simp only [Frame.TraceGenerator.tests,List.forall_mem_cons]
  refine ⟨?_,?_,List.forall_mem_nil _⟩
  · intro i w k l
    simp only [Frame.TraceGenerator.total,Tables.nz,Tables.is0,Tables.O,FiniteTest.holds,
      FiniteTest.withValues,Tables.x,Tables.y,Pure.pair,evaluate_subst,g.specialized,
      Carrier.calc,FiniteTest.args,h.zero,impl_flag h,impl_index h,h.as_num,
      h.as_pair traceOps.toCore,h.unary g.program.pr,fuel]
    rw [halting,a.enough_eq,a.left_pair,a.right_pair,ite_eq_left rfl]
    exact a.one_ne_zero
  · intro i u k l
    simp only [Frame.TraceGenerator.sound,Tables.nz,Tables.is0,Tables.O,FiniteTest.holds,
      FiniteTest.withValues,Tables.x,Tables.y,Tables.fst,Pure.pair,evaluate_subst,g.specialized,
      Carrier.calc,FiniteTest.args,h.zero,impl_flag h,impl_index h,impl_value h,h.as_num,
      h.as_pair traceOps.toCore,h.as_left traceOps.toCore]
    intro s
    rw [value,a.answer_eq,ite_eq_right s,expr]

theorem all_tests :
    ∀ t ∈ System.tests ++ Frame.pairedMachine.program.tests, FiniteTest.Valid C t := by
  let D := traceOps.toWordOps.frame a
  have hd : vocabulary.Implements D.toCarrier M := vocabulary.numeric_impl M
  simp only [System.tests,Frame.jumpTests,List.forall_mem_append]
  refine ⟨⟨⟨⟨⟨(Tables.valid_tests C).mpr (h.base_tests traceOps.toWordOps a),
    (Tables.valid_syntaxTests C).mpr (h.syntax_tests traceOps.toSyntaxOps a)⟩,
    (Tables.valid_domainTests C).mpr (h.domain_tests traceOps.toDomainOps a)⟩,
    h.trace_tests traceOps a⟩,⟨?_,?_⟩⟩,?_⟩
  · apply check h a Frame.projector
      (indexed.detect Frame.stageMachine (indexed.oneCode Frame.stopped_pr))
    · intro i u
      unfold flags haltCode Vocabulary.detect
      rw [a.route_miss project_distinct,a.route_hit]
    · intro i u
      unfold outputs report
      rw [a.route_miss project_distinct,a.route_hit]
    · intro i
      exact (hd.project traceOps indexed_ops i).trans (h.evaluate _ _)
  · apply check h a Frame.stageMachine (indexed.oneCode Frame.stopped_pr)
    · intro i u
      unfold flags haltCode Vocabulary.detect
      rw [a.route_miss stage_distinct,a.route_miss generators_distinct.symm,a.route_hit]
    · intro i u
      unfold outputs report
      rw [a.route_miss stage_distinct,a.route_miss generators_distinct.symm,a.route_hit]
    · intro i
      have shared : indexed.twoCode Frame.indexNat_pr = vocabulary.twoCode Frame.indexNat_pr :=
        (prescribed indexed.second (List.mem_cons_self ..) std_address _).trans
          (prescribed vocabulary.second (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            std_address _).symm
      exact (hd.stage traceOps indexed_ops a shared i).trans (h.evaluate _ _)
  · apply check h a Frame.pairedMachine haltCode
    · intro i u; exact a.route_hit ..
    · intro i u; exact a.route_hit ..
    · intro i
      exact (paired_eval hd a i).trans (h.evaluate _ _)

end Idempotent_Ultrafilters.Higher.Second.Bridge
