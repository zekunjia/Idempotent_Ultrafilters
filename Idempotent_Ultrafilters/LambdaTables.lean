module

public import Idempotent_Ultrafilters.LambdaOpApprox
public import Idempotent_Ultrafilters.LambdaLeafOpen
public import Idempotent_Ultrafilters.NumericalJoined

/-! # Uniform Baire codes for variable-height trees and truth lookups -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Internal.Jump.Prefix

variable {C : Frame indexed}

def lookupBase (B : C.Real) (n : C.Num) (X : C.Real) :=
  C.joined B X (C.unary arg_pr n)

def queried (B : C.Real) (i : C.Num) (X : C.Real) :=
  ∃ t : C.Real, C.Ranked (C.joined B X) t ∧ C.column t (C.left i) (C.right i)

theorem query_iff (B : C.Real) (i : C.Num) (X : C.Real) :
    (Op.ofJump C step).accepts (lookupBase B) i X ↔ queried B i X := by
  simp only [Op.accepts,Op.Rows,Op.eval_ofJump,lookupBase,queried,Ranked]

theorem query_approx (hu : C.Projects) (ht : C.Iterations) (B : C.Real) :
    C.Approx (queried B) := by
  have b (X) : Numeric C [N] fun e => lookupBase B e.2 X :=
    (C.joined_numeric B X).sub_one (P := C.joined B X) (Poly.last.unary arg_pr)
  have a : C.Approx (lookupBase B) :=
    (C.joined_approx B).reindex (f := C.unary arg_pr) (Poly.last.unary arg_pr)
  exact ((Op.ofJump C step).approx hu ht b a).congr fun i X _ => query_iff B i X

def root (c : C.Real) (h : C.Num) (X : C.Real) :=
  ∃ t : C.Real, (VarTree.op c).Rows (fun i => VarTree.leaves c i X) (C.column t) ∧
    C.column t h C.zero

theorem root_approx (hu : C.Projects) (ht : C.Iterations) (c : C.Real) :
    C.Approx (root c) := by
  have a := (VarTree.op c).approx hu ht (VarTree.leaves_numeric hu c) (VarTree.leaves_approx hu c)
  apply (a.reindex (f := fun h => C.pair h C.zero) (Poly.last.pair (.const C.zero))).congr
  intro i X _
  simp only [Op.accepts,left_pair,right_pair,root]

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
