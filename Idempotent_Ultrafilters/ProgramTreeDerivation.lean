module

public import Idempotent_Ultrafilters.ProgramLambdaTests
public import Idempotent_Ultrafilters.ProgramTreeTests
public import Idempotent_Ultrafilters.LambdaLowElementaryTrees
public import Idempotent_Ultrafilters.LambdaLowCore
public import Idempotent_Ultrafilters.LambdaRecursiveProof

/-! # Variable tree disagreement using only recursion and truth -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda Lambda.Henkin Lambda.Henkin.Tables

namespace Vocabulary

variable {V : Vocabulary}

/-- Program equations are discharged before applying the low-sort transfer. -/
theorem discharge {p q : Form []} {H : List (Form [])}
    (d : Bare (p::H) q) (e : Bare [] p) : Bare H q :=
  Proof.mp (.intro d) (e.mono (List.nil_subset _))

theorem lambda_tree (k : V.TreeOps) :
    Bare [] (lambdaTree.expand V.expansion) :=
  V.expanded_tests _ fun C => (valid_treeTests _).mpr
    ((V.implements C).tree_tests k C.programs_arithmetic)

theorem tree_derivation (k : V.TreeOps) :
    Bare [truthSets.expand V.expansion] (boundedTreeUniform.expand V.expansion) := by
  have d := Henkin.trees_from_finite_tests.expand V.expansion
  simp only [List.map_cons,List.map_nil] at d
  exact discharge (discharge (discharge d (lambda_base k.toWordOps))
    (lambda_syntax k.toSyntaxOps)) (lambda_tree k)

open Lambda.Low in
theorem tree_low (k : V.TreeOps) :
    Derive .recursion [truthSets.expand V.expansion] (boundedTreeUniform.expand V.expansion) := by
  refine conserve (by simp) ?_ (boundedTreeUniform_local.expand _) (tree_derivation k)
  simp only [List.forall_mem_cons]
  exact ⟨truthSets_local.expand _,List.forall_mem_nil _⟩

end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
