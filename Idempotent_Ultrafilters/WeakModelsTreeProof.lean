module

public import Idempotent_Ultrafilters.WeakModelsTree
public import Idempotent_Ultrafilters.FcCalibration

/-! # Deriving the tree-to-query sentence in the three calculi

The selected numerical implementations are retained when passing to
weak frames. The query compiler therefore uses precisely the programs
of the chain in which its output is interpreted.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher

open PRCode (Vocabulary)

namespace Lambda.Henkin.VarTree

theorem queries_recursion {V : Vocabulary} (k : V.TreeOps) (l : V.QueryOps) :
    Bare [truthSets.expand V.expansion] (queries.expand V.expansion) := by
  suffices g : Bare [] ((Form.imp truthSets queries).expand V.expansion) from
    Proof.mp g.add first
  refine Exists.elim (AliasBackground.complete (rules := .recursion)
    (T := AliasBackground.Alias V) (p := .imp truthSets queries) ?_)
    (fun _ h => AliasBackground.eliminate h.1 h.2)
  intro C e h
  have d := AliasBackground.implements h
  apply Chain.holds_imp.mpr
  intro t
  have b := d.base_tests k.toWordOps C.programs_arithmetic
  let v := Chain.basicLaws b
  let _ : v.model.SyntaxLaws := Chain.basicSyntax b
    (d.syntax_tests k.toSyntaxOps C.programs_arithmetic)
  let _ : Frame.VarTree.Laws v.model := ⟨fun _ => d.tree_tests k C.programs_arithmetic⟩
  let _ : v.model.DomainLaws := ⟨fun _ => d.domain_tests l.toDomainOps C.programs_arithmetic⟩
  have s := v.holds_truthSets.mp t
  let w := C.weak d k.toCore v ⟨v.model.project_of_sat s⟩
  exact holds_queries v (w.tree_queries l s)

theorem queries_derived :
    Strict.Derive [Strict.present truthSets] (Strict.present queries) ∧
      SK.Derive [SK.present truthSets] (SK.present queries) :=
  BaireScheme.translate queries_local Low.truthSets_local
    (queries_recursion PRCode.Vocabulary.labels_tree PRCode.Vocabulary.labels_query)

end Lambda.Henkin.VarTree

namespace Fc.Programs

open Henkin
open Lambda.Henkin (Frame)

theorem tree_queries {V : Vocabulary} (k : V.TreeOps) (l : V.QueryOps) :
    Proves V (.imp truthSets VarTree.queries) := by
  apply prove
  intro C d
  apply Chain.holds_imp.mpr
  intro t
  have b := d.implements.base_tests k.toWordOps d.arithmetic
  let v := Chain.basicLaws b
  let _ : v.model.SyntaxLaws := Chain.basicSyntax b
    (d.implements.syntax_tests k.toSyntaxOps d.arithmetic)
  let _ : Frame.VarTree.Laws v.model := ⟨fun _ => d.implements.tree_tests k d.arithmetic⟩
  let _ : v.model.DomainLaws := ⟨fun _ => d.implements.domain_tests l.toDomainOps d.arithmetic⟩
  have h := v.holds_truthSets.mp t
  let w := d.weak k.toCore v ⟨v.model.project_of_sat h⟩
  exact VarTree.holds_queries v (w.tree_queries l h)

open PRCode.Vocabulary in
theorem tree_queries_finite :
    ∃ heads extra, BasicProof (truthSets :: presentation joint heads extra) VarTree.queries := by
  obtain ⟨heads,extra,a⟩ := common_presentation (V := joint) [.imp truthSets VarTree.queries]
    (List.forall_mem_singleton.mpr (tree_queries joint_tree joint_query))
  exact ⟨heads,extra,.mp (a _ (List.mem_singleton_self _)).add first⟩

end Fc.Programs

end Idempotent_Ultrafilters.Higher
