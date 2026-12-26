module

public import Idempotent_Ultrafilters.ProgramMix
public import Idempotent_Ultrafilters.ProgramTreeTests
public import Idempotent_Ultrafilters.ProgramDistinctTree
public import Idempotent_Ultrafilters.ProgramDistinctTrim

/-! # One vocabulary for tree codes and compositional queries -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


namespace Vocabulary

def joint1 := tree1 ++ [mix]
def joint2 := tree2 ++ [trim]

theorem sample_joint1 : (joint1.map standard.unary).map sample1 =
    [[4,2,6],[2,0,4],[0,0,0],[1,1,1],[1,0,1],[1,1,2],[2,1,2],[9,1,25],[11,7,27],
      [2,1,1],[3,2,5]] := by
  have d : (([depth].map standard.unary).map sample1) = [[2,1,1]] :=
    congrArg (fun x => [x]) sample_depth
  have r : (([mix].map standard.unary).map sample1) = [[3,2,5]] := by
    change [sample1 standard.mix] = _
    simp only [sample1,std_mix]
    decide
  simp only [joint1,tree1,term1,List.map_append,sample_core1,sample_symbols1,d,r]
  rfl

theorem joint1_distinct : (joint1.map standard.unary).Nodup := by
  apply List.Nodup.of_map sample1
  rw [sample_joint1]
  decide

theorem joint2_distinct : (joint2.map standard.binary).Nodup := by
  apply List.Nodup.of_map sample2
  have d : (([child].map standard.binary).map sample2) = [[13,37,15,3]] :=
    congrArg (fun x => [x]) sample_child
  have r : (([trim].map standard.binary).map sample2) = [[2,3,2,2]] := by
    change [sample2 standard.trim] = _
    rw [show standard.trim = Internal.SatLang.clip from funext fun p => funext (std_trim p),
      sample_clip]
  simp only [joint2,tree2,term2,List.map_append,sample_core2,sample_history2,sample_word2,
    sample_symbols2,d,r]
  decide

def joint : Vocabulary := ⟨joint1,joint2,joint1_distinct,joint2_distinct⟩

theorem joint_syntax : joint.SyntaxOps :=
  term_extend (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
    (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))

theorem joint_tree : joint.TreeOps :=
  ⟨joint_syntax,List.mem_append_left _ tree_depth,List.mem_append_left _ tree_child⟩

theorem joint_query : joint.QueryOps :=
  ⟨⟨joint_syntax,List.mem_append_right _ (List.mem_singleton_self _)⟩,
    List.mem_append_right _ (List.mem_singleton_self _)⟩

end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
