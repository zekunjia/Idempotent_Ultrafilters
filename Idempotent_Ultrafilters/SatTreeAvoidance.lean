module

public import Idempotent_Ultrafilters.LambdaEnrichedTable
public import Idempotent_Ultrafilters.SatIterations
public import Idempotent_Ultrafilters.LambdaOpenClash

/-! # Single-set tree disagreement using only finite numerical tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool} {C : Frame indexed}

open VarTree

theorem SatAll.tree_disagreement [C.SyntaxLaws] [VarTree.Laws C] (ht : C.SatAll)
    {u : C.Functional} (hu : C.Free u) (h : C.Num) (c : C.Real) :
    ∃ X : C.Real, C.Bits X ∧ ¬ (C.answer u X = C.zero ↔
      ∃ V, AtHeight h c X V ∧ C.read V C.zero = C.zero) := by
  obtain ⟨X,b,d⟩ := (root_approx hu.toProjects ht.iterations c).disagree hu h
  exact ⟨X,b,fun e => d (e.trans (root_iff hu.toProjects ht.iterations h c X))⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
