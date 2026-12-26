module

public import Idempotent_Ultrafilters.LambdaVarTree
public import Idempotent_Ultrafilters.LambdaOpPred

/-! # The open set determined by a list of leaf strings -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.VarTree

variable {indexed : Bool}

variable {C : Frame indexed}

def leafRegion (c : C.Real) (t p : C.Num) :=
  ∃ j, C.LT j (C.unary FixedTree.size_pr (C.read c t)) ∧
    C.Prefix (C.binary FixedTree.entry_pr (C.read c t) j) p

theorem leafRegion_up (c : C.Real) (t : C.Num) : C.Up (leafRegion c t) := by
  rintro p q e ⟨j,hj,a⟩
  exact ⟨j,hj,a.trans e⟩

theorem leafRegion_binary (hu : C.Projects) (c : C.Real) : Binary C (leafRegion c) := by
  unfold Binary leafRegion
  apply Numeric.ex hu
  have lab : Poly C [N,N,N] (fun e => C.read c e.1.1.2) :=
    Poly.read c Poly.last.wk.wk
  exact (Poly.last.lt (lab.unary FixedTree.size_pr)).and
    ((lab.binary FixedTree.entry_pr Poly.last).prefix Poly.last.wk)

theorem leaves_iff (c : C.Real) (t : C.Num) (X : C.Real) :
    leaves c t X ↔ C.Hits X (leafRegion c t) := by
  constructor
  · rintro ⟨j,hj,a⟩
    exact ⟨_,a,j,hj,C.prefix_refl _⟩
  · rintro ⟨p,a,j,hj,e⟩
    exact ⟨j,hj,a.shorten e⟩

theorem leaves_numeric (hu : C.Projects) (c X : C.Real) :
    Numeric C [N] fun e => leaves c e.2 X :=
  (Numeric.hits hu X (Γ := [N]) (A := fun e => leafRegion c e.2)
    (leafRegion_binary hu c)).congr (fun e => (leaves_iff c e.2 X).symm)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.VarTree
