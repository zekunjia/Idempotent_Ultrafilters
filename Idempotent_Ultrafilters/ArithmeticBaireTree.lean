module

public import Idempotent_Ultrafilters.ArithmeticBaireFixed
public import Idempotent_Ultrafilters.LambdaBaireInternal
public import Idempotent_Ultrafilters.LambdaElementaryTrees
public import Idempotent_Ultrafilters.ProgramTreeDerivation

/-! # Object-language disjoint codes for arbitrary internal tree heights -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace Henkin.BaireScheme

open Chain

open PRCode PRCode.Vocabulary

def trees : Form [N,R,R] := VarTree.bounded (.var .zero) (.succ (.succ .zero)) (.succ .zero)

theorem tree_realize {C : Chain .recursion} (v : C.Framed false)
    [v.model.SyntaxLaws] [Frame.VarTree.Laws v.model]
    (t : v.model.SatAll) (e : Assignment C.tower [R]) :
    C.Holds e (statement trees) := by
  apply realize v
  apply Frame.Approx.baire _ ⟨v.model.project_of_sat t⟩
  apply (t.disjoint_trees (embed C (e .zero))).approx.congr
  intro i X _
  rw [trees,VarTree.holds_bounded_in v]
  simp only [input,val_var,Assignment.cons,embed_repr]

theorem tree_tests :
    Bare [Tables.lambdaBase,Tables.lambdaSyntax,Tables.lambdaTree,truthSets]
      (close (statement trees)) := by
  apply (allLogic .recursion).complete
  intro (C : Chain .recursion) e h
  have he : @e = @C.emptyAssignment := by funext t x; cases x
  subst e
  have b := (Tables.holds_lambdaBase C).mp (h _ (by simp))
  have s := (Tables.holds_lambdaSyntax C).mp (h _ (by simp))
  have t := (Tables.holds_lambdaTree C).mp (h _ (by simp))
  let v := Chain.basicLaws b
  let _ : v.model.SyntaxLaws := Chain.basicSyntax b s
  let _ : Frame.VarTree.Laws v.model := ⟨fun _ => t⟩
  exact universal (tree_realize v (v.holds_truthSets.mp (h _ (by simp))))

theorem tree_recursion {V : Vocabulary} (k : V.TreeOps) :
    Bare [truthSets.expand V.expansion] ((close (statement trees)).expand V.expansion) := by
  have d := tree_tests.expand V.expansion
  simp only [List.map_cons,List.map_nil] at d
  exact discharge (discharge (discharge d (lambda_base k.toWordOps))
    (lambda_syntax k.toSyntaxOps)) (lambda_tree k)

end Henkin.BaireScheme

end Idempotent_Ultrafilters.Higher.Lambda
