module

public import Idempotent_Ultrafilters.ProgramSplit
public import Idempotent_Ultrafilters.LambdaCommonNumbers

/-! # One numerical vocabulary for uniform compilation and syntax -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda Lambda.Henkin

namespace Vocabulary

def splitSymbols : List (PRCode 1) := [pathHead,pathRest,history.length]

theorem sample_split : (splitSymbols.map standard.unary).map sample1 =
    [[0,0,2],[1,0,0],[1,1,3]] := by
  change [sample1 standard.pathHead,sample1 standard.pathRest,
    sample1 (standard.length history)] = _
  have x : 3 = FixedTree.child 1 0 := rfl
  have y : 1 = FixedTree.child 0 0 := rfl
  have z : 5 = FixedTree.child 0 2 := rfl
  have e : TreeCode.parts 3 = (0,1) := by
    rw [x,TreeCode.parts_child,ite_eq_right (by decide),y,TreeCode.parts_child,ite_eq_left rfl]
  have f : TreeCode.parts 5 = (2,0) := by rw [z,TreeCode.parts_child,ite_eq_left rfl]
  have g : TreeCode.parts 1 = (0,0) := by rw [y,TreeCode.parts_child,ite_eq_left rfl]
  have l (s : List ℕ) : standard.length history (Encodable.encode s) = s.length :=
    std_encode_length s
  have a : standard.length history 3 = 1 := l [1]
  have b : standard.length history 1 = 1 := l [0]
  have c : standard.length history 5 = 3 := l [0,0,0]
  simp only [sample1,std_pathHead,std_pathRest,TreeCode.head,TreeCode.tail,e,f,g,a,b,c]

theorem split_distinct : ((joint1 ++ splitSymbols).map standard.unary).Nodup := by
  apply List.Nodup.of_map sample1
  rw [List.map_append,List.map_append,sample_joint1,sample_split]
  decide

def labels : Vocabulary :=
  ⟨joint1 ++ splitSymbols,joint2,split_distinct,joint2_distinct⟩

theorem labels_tree : labels.TreeOps :=
  ⟨term_extend (fun _ h => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ h))) (fun _ h => List.mem_append_left _ (List.mem_append_left _ h)),
    List.mem_append_left _ joint_tree.depth,joint_tree.child⟩

theorem labels_query : labels.QueryOps :=
  ⟨⟨labels_tree.toSyntaxOps,List.mem_append_right _ (List.mem_singleton_self _)⟩,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))⟩

variable (C : Chain .recursion)

theorem label_head : (labels.carrier C).unary TreeCode.head_pr = C.programs.pathHead :=
  (labels.implements C).use1 _ (x := pathHead)
    (List.mem_append_right _ (by simp [splitSymbols])) (funext std_pathHead)

theorem label_rest : (labels.carrier C).unary TreeCode.tail_pr = C.programs.pathRest :=
  (labels.implements C).use1 _ (x := pathRest)
    (List.mem_append_right _ (by simp [splitSymbols])) (funext std_pathRest)

theorem label_size : (labels.carrier C).unary FixedTree.size_pr = C.programs.length history :=
  (labels.implements C).use1 _ (x := history.length)
    (List.mem_append_right _ (by simp [splitSymbols])) (funext std_history_length)

theorem label_entry : (labels.carrier C).binary FixedTree.entry_pr = C.programs.entry :=
  (labels.implements C).use2 _ (x := entry) (labels_tree.history (by simp [history2]))
    (funext fun x => funext (std_entry x))

end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
