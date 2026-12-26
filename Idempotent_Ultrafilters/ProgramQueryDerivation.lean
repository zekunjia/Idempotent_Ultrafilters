module

public import Idempotent_Ultrafilters.ProgramTreeDerivation
public import Idempotent_Ultrafilters.ProgramJoint
public import Idempotent_Ultrafilters.LambdaLowQueries

/-! # Coded disagreement without extra numerical assumptions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda Lambda.Henkin Lambda.Henkin.Tables

namespace Vocabulary

variable {V : Vocabulary}

theorem lambda_domain (k : V.DomainOps) :
    Bare [] (lambdaDomain.expand V.expansion) :=
  V.expanded_tests _ fun C => (valid_domainTests _).mpr
    ((V.implements C).domain_tests k C.programs_arithmetic)

theorem lambda_odd (k : V.QueryOps) :
    Bare [] ((FiniteTest.lambdaForm Frame.oddTest).expand V.expansion) := by
  apply (allLogic .recursion).complete
  intro (C : Chain .recursion) e _
  have he : @e = @C.emptyAssignment := by funext t v; cases v
  subst e
  exact (V.expanded_test C _).mpr ((V.implements C).odd_test k C.programs_arithmetic)

theorem query_derivation (k : V.QueryOps) :
    Bare [] (codedQueries.expand V.expansion) := by
  have d := Henkin.coded_from_finite_tests.expand V.expansion
  simp only [queryTests,List.map_cons,List.map_nil] at d
  exact discharge (discharge (discharge (discharge d (lambda_base k.toWordOps))
    (lambda_syntax k.toSyntaxOps)) (lambda_domain k.toDomainOps)) (lambda_odd k)

open Lambda.Low in
theorem query_low (k : V.QueryOps) : Derive .recursion [] (codedQueries.expand V.expansion) :=
  conserve (by simp) (by simp) (codedQueries_local.expand _) (query_derivation k)

end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
