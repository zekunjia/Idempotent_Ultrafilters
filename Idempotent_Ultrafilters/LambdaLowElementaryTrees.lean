module

public import Idempotent_Ultrafilters.LambdaElementaryTrees
public import Idempotent_Ultrafilters.LambdaLowTests
public import Idempotent_Ultrafilters.LambdaLowSentences
public import Idempotent_Ultrafilters.LambdaLowTransfer

/-! # The variable-height finite-basis theorem with only low-sort quantifiers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

open Henkin Henkin.Tables

theorem trees_from_finite_tests :
    Derive .recursion [lambdaBase,lambdaSyntax,lambdaTree,truthSets] boundedTreeUniform := by
  refine conserve (by simp) ?_ boundedTreeUniform_local Henkin.trees_from_finite_tests
  simp only [List.forall_mem_cons]
  exact ⟨lambdaList_local Tables.tests,lambdaList_local syntaxTests,lambdaList_local treeTests,
    truthSets_local,List.forall_mem_nil _⟩

end Idempotent_Ultrafilters.Higher.Lambda.Low
