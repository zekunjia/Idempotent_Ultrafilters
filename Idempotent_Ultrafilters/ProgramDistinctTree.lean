module

public import Idempotent_Ultrafilters.ProgramDistinctTerm
public import Idempotent_Ultrafilters.ProgramTreeTests

/-! # Adding tree paths to the term vocabulary -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Vocabulary

open Lambda.Henkin

theorem sample_depth : sample1 standard.depth = [2,1,1] := by
  have d (x i : ℕ) : standard.depth (FixedTree.child x i) = standard.depth x + 1 := by
    rw [std_depth,std_depth,Frame.VarTree.depth_child]
  change [standard.depth (FixedTree.child (FixedTree.child 0 0) 0),
    standard.depth (FixedTree.child 0 0),standard.depth (FixedTree.child 0 2)] = _
  simp only [d,show standard.depth 0 = 0 from standard_arithmetic.depth_zero]

theorem sample_child : sample2 standard.child = [13,37,15,3] := by
  simp only [sample2,std_child]
  decide

def tree1 := term1 ++ [depth]
def tree2 := term2 ++ [child]

theorem tree1_distinct : (tree1.map standard.unary).Nodup := by
  apply List.Nodup.of_map sample1
  have r : (([depth].map standard.unary).map sample1) = [[2,1,1]] :=
    congrArg (fun x => [x]) sample_depth
  simp only [tree1,term1,List.map_append,sample_core1,sample_symbols1,r]
  decide

theorem tree2_distinct : (tree2.map standard.binary).Nodup := by
  apply List.Nodup.of_map sample2
  have r : (([child].map standard.binary).map sample2) = [[13,37,15,3]] :=
    congrArg (fun x => [x]) sample_child
  simp only [tree2,term2,List.map_append,sample_core2,sample_history2,sample_word2,sample_symbols2,r]
  decide

def tree : Vocabulary := ⟨tree1,tree2,tree1_distinct,tree2_distinct⟩

theorem tree_syntax : tree.SyntaxOps :=
  term_extend (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_left _ h)

theorem tree_depth : depth ∈ tree.unary := by simp [tree,tree1]
theorem tree_child : child ∈ tree.binary := by simp [tree,tree2]

theorem tree_ops : tree.TreeOps := ⟨tree_syntax, tree_depth, tree_child⟩

end Idempotent_Ultrafilters.Higher.PRCode.Vocabulary
