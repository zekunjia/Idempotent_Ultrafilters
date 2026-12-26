module

public import Idempotent_Ultrafilters.ProgramEvaluated
public import Idempotent_Ultrafilters.ProgramSyntaxTests
public import Idempotent_Ultrafilters.LambdaCompleteness

/-! # Discharging the arithmetic hypotheses in recursion-only derivations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda Lambda.Henkin Lambda.Henkin.FiniteTest

namespace Vocabulary

variable (V : Vocabulary)

theorem expanded_test (C : Chain .recursion) (p : FiniteTest) :
    C.Holds C.emptyAssignment ((lambdaForm p).expand V.expansion) ↔
      Valid (V.carrier C) p := by
  rw [valid_lift (C := V.carrier C) (embed_surjective C N)]
  simp only [lambdaForm,Form.expand,Chain.holds_all]
  refine forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun c => forall_congr' fun d => ?_
  let e : Assignment C.tower [N,N,N,N] := Assignment.cons d
    (Assignment.cons c (Assignment.cons b (Assignment.cons a C.emptyAssignment)))
  apply matrix_correct (fun t : Form [N,N,N,N] => C.Holds e (t.expand V.expansion))
  · intro s t
    rw [lambdaEq,Form.expand,Chain.holds_eq,V.expanded_value,V.expanded_value,lambdaVars,
      args_map (fun q : Term [N,N,N,N] N => C.val e (q.expand V.expansion))]
    rfl
  · exact Chain.holds_bot
  · exact fun _ _ => Chain.holds_imp
  · exact fun _ _ => Chain.holds_and

theorem expanded_tests (l : List FiniteTest)
    (h : ∀ C : Chain .recursion, ∀ p ∈ l, Valid (V.carrier C) p) :
    Bare [] ((lambdaList l).expand V.expansion) := by
  apply (allLogic .recursion).complete
  intro (C : Chain .recursion) e _
  have he : @e = @C.emptyAssignment := by funext t v; cases v
  subst e
  exact (conjunction_iff
    (s := fun q : Form [] => C.Holds C.emptyAssignment (q.expand V.expansion))
    (ofTest := lambdaForm) (top := .imp .bot .bot) (both := .and)
    (Chain.holds_imp.mpr id) (fun _ _ => Chain.holds_and)
    (V.expanded_test C) l).mpr (h C)

variable {V}

theorem lambda_base (h : V.WordOps) :
    Bare [] ((lambdaList Tables.tests).expand V.expansion) :=
  V.expanded_tests _ fun C => (Tables.valid_tests _).mpr
    ((V.implements C).base_tests h C.programs_arithmetic)

theorem lambda_syntax (h : V.SyntaxOps) :
    Bare [] (Tables.lambdaSyntax.expand V.expansion) :=
  V.expanded_tests _ fun C => (Tables.valid_syntaxTests _).mpr
    ((V.implements C).syntax_tests h C.programs_arithmetic)

end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
