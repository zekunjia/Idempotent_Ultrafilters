module

public import Idempotent_Ultrafilters.LambdaElementaryFrame
public import Idempotent_Ultrafilters.LambdaEnriched
public import Idempotent_Ultrafilters.NumericalSatProjection
public import Idempotent_Ultrafilters.NumericalTableSyntax
public import Idempotent_Ultrafilters.NumericalTableSat
public import Idempotent_Ultrafilters.NumericalTableTree
public import Idempotent_Ultrafilters.SatTreeAvoidance

/-!
# Variable-height disagreement over a finite numerical basis

Projection on registers comes from the satisfaction hypothesis. The only
arithmetic hypotheses are the closed sentences on the three finite lists.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

open Chain Tables

section

variable {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
  (d : C.Framed indexed) [d.model.SyntaxLaws]

theorem Chain.Framed.satFree {u : Elem C F} (h : C.Free u) (s : d.model.SatAll) :
    d.model.Free u :=
  ⟨⟨d.model.project_of_sat s⟩,(d.tests h).opposite⟩

variable [Frame.VarTree.Laws d.model]

theorem Chain.Framed.bounded_disagreement {Γ : Ctx} {e : Assignment C.tower Γ}
    (s : d.model.SatAll) {u : Term Γ F} (hu : C.Holds e (free u))
    (c : Var Γ R) (h : Term Γ N) :
    C.Holds e (disagreement u (VarTree.bounded h.wk c.succ .zero)) := by
  have f := d.satFree (free_of_holds hu) s
  obtain ⟨X,b,no⟩ := s.tree_disagreement f (C.val e h) (embed C (e c))
  rw [d.holds_disagreement]
  refine ⟨X,b,?_⟩
  rw [VarTree.holds_bounded_in d,val_wk,val_var,val_var]
  change ¬ (_ ↔ ∃ V, Frame.VarTree.AtHeight (C := d.model) (C.val e h)
    (embed C (e c)) (embed C (repr C X)) V ∧ apply C V C.zero = C.zero)
  rwa [embed_repr]

theorem Chain.Framed.trees {e : Assignment C.tower []} (s : d.model.SatAll) :
    C.Holds e boundedTreeUniform := by
  simp only [boundedTreeUniform,uniformSentence,holds_all,holds_imp]
  intro u c n hu
  exact d.bounded_disagreement s hu (.succ .zero) (.var .zero)

end

theorem trees_from_finite_tests :
    Bare [lambdaBase,lambdaSyntax,lambdaTree,truthSets] boundedTreeUniform := by
  apply (allLogic .recursion).complete
  intro C e prem
  have he : @e = @Chain.emptyAssignment .recursion C := by
    funext σ v
    exact nomatch v
  subst e
  have b := (holds_lambdaBase C).mp (prem lambdaBase (by simp))
  have s := (holds_lambdaSyntax C).mp (prem lambdaSyntax (by simp))
  have t := (holds_lambdaTree C).mp (prem lambdaTree (by simp))
  let d := Chain.basicLaws b
  let _ : d.model.SyntaxLaws := Chain.basicSyntax b s
  let _ : Frame.VarTree.Laws d.model := ⟨fun _ => t⟩
  exact d.trees (d.holds_truthSets.mp (prem truthSets (by simp)))

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
