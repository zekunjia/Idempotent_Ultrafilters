module

public import Idempotent_Ultrafilters.ProgramGeneratorTests

/-! # The four generator tests from recursion and induction -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda Lambda.Henkin

namespace Vocabulary

theorem Implements.jump_tests {C : Carrier} {M : Model C.Num} (h : machines.Implements C M)
    (a : M.Arithmetic) : ∀ t ∈ Frame.jumpTests, FiniteTest.Valid C t := by
  let D := machines_ops.toWordOps.frame a
  have hd : machines.Implements D.toCarrier M := machines.numeric_impl M
  rw [Frame.jumpTests,List.forall_mem_append]
  constructor
  · apply h.generator_tests Frame.projector a
      (indexed.detect Frame.stageMachine (indexed.oneCode Frame.stopped_pr))
    · intro i u
      exact a.route_hit ..
    · intro i u
      exact a.route_hit ..
    · intro i
      exact (hd.project machines_ops indexed_ops i).trans (h.evaluate _ _)
  · apply h.generator_tests Frame.stageMachine a (indexed.oneCode Frame.stopped_pr)
    · intro i u
      unfold haltCode detect
      rw [a.route_miss generators_distinct.symm,a.route_hit]
    · intro i u
      unfold readCode report
      rw [a.route_miss generators_distinct.symm,a.route_hit]
    · intro i
      have shared : indexed.twoCode Frame.indexNat_pr = machines.twoCode Frame.indexNat_pr :=
        (prescribed indexed.second (List.mem_cons_self ..) std_address _).trans
          (prescribed machines.second (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            std_address _).symm
      exact (hd.stage machines_ops indexed_ops a shared i).trans (h.evaluate _ _)

theorem machines_all {C : Carrier} {M : Model C.Num} (h : machines.Implements C M)
    (a : M.Arithmetic) :
    ∀ t ∈ Second.System.tests, FiniteTest.Valid C t := by
  simp only [Second.System.tests,List.forall_mem_append]
  exact ⟨⟨⟨⟨(Tables.valid_tests C).mpr (h.base_tests machines_ops.toWordOps a),
    (Tables.valid_syntaxTests C).mpr (h.syntax_tests machines_ops.toSyntaxOps a)⟩,
    (Tables.valid_domainTests C).mpr (h.domain_tests machines_ops.toDomainOps a)⟩,
    h.trace_tests machines_ops a⟩,h.jump_tests a⟩

end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
