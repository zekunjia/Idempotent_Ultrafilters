module

public import Idempotent_Ultrafilters.FcElementaryFinite
public import Idempotent_Ultrafilters.FcBounded
public import Idempotent_Ultrafilters.NumericalTableTree

/-!
# Variable-height disagreement in the elementary combinator calculus

Only the three finite lists of arithmetical tests and the satisfaction
sentence appear as hypotheses. In particular the existential projection
for the ordinary register pairing is supplied by the satisfaction table.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

open Lambda.Henkin.Tables

theorem trees_from_finite_tests :
    BasicProof [fcBase, fcSyntax, fcTree, truthSets] boundedTreeUniform := by
  apply complete_finite
  intro C d _ prem
  have t := (holds_fcTree C).mp (prem fcTree (by simp))
  let _ : Lambda.Henkin.Frame.VarTree.Laws d.model := ⟨fun _ => t⟩
  exact d.trees (d.holds_truthSets.mp (prem truthSets (by simp)))

end Idempotent_Ultrafilters.Higher.Fc.Henkin
