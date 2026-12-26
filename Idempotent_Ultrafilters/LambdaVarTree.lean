module

public import Idempotent_Ultrafilters.LambdaFixedTree
public import Idempotent_Ultrafilters.LambdaOp
public import Idempotent_Ultrafilters.LambdaRegions

/-! # Leaf and branching operations at arbitrary internal tree addresses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.VarTree

variable {indexed : Bool}

variable {C : Frame indexed}

def leaves (c : C.Real) (t : C.Num) (X : C.Real) : Prop :=
  ∃ j, C.LT j (C.unary FixedTree.size_pr (C.read c t)) ∧
    C.Along (C.binary FixedTree.entry_pr (C.read c t) j) X

def op (c : C.Real) : Op C :=
  let zero := Op.test (C := C) (fun t => C.read c t = C.zero)
    (Numeric.zero (Poly.read c Poly.last))
  let p := Op.pre (C := C) (fun r => C.binary FixedTree.child_pr (C.left r) (C.right r))
    (Poly.last.left.binary FixedTree.child_pr Poly.last.right) .read
  .neg (.conj (.neg (.conj zero (.ex p))) (.neg (.conj (.neg zero) (.neg (.ex (.neg p))))))

theorem eval_op (c : C.Real) (Y : C.Num → Prop) (z : C.Num) :
    (op c).eval Y z ↔
      (C.read c z = C.zero ∧ ∃ i, Y (C.binary FixedTree.child_pr z i)) ∨
      (C.read c z ≠ C.zero ∧ ∀ i, Y (C.binary FixedTree.child_pr z i)) := by
  simp only [op, Op.eval, C.left_pair, C.right_pair, not_exists, not_not]
  tauto

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.VarTree
