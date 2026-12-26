module

public import Idempotent_Ultrafilters.LambdaRegister
public import Idempotent_Ultrafilters.LambdaTruth

/-! # Ranked truth tables with indices in the numerical quotient -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable (C : Frame indexed)

def jump (B : C.Num → Prop) : Internal.Jump.Formula → C.Num → Prop
  | .zero, n => n = C.zero
  | .read, n => B n
  | .neg p, n => ¬ jump B p n
  | .both p q, n => jump B p n ∧ jump B q n
  | .ex p, n => ∃ m, jump B p (C.pair n m)
  | .pre _ hf p, n => jump B p (C.unary hf n)

def column (t : C.Real) (r z : C.Num) : Prop :=
  C.read t (C.pair r z) = C.zero

theorem Numeric.column {C : Frame indexed} {Γ : Ctx} (t : C.Real) {i z : Args C Γ → C.Num}
    (a : Poly C Γ i) (b : Poly C Γ z) :
    Numeric C Γ (fun e => C.column t (i e) (z e)) :=
  Numeric.zero (Poly.read t (a.pair b))


def Ranked (B : C.Num → Prop) (t : C.Real) : Prop :=
  (∀ z, C.column t C.zero z ↔ B (C.unary Internal.Jump.Prefix.arg_pr z)) ∧
  ∀ r z, C.column t (C.succ r) z ↔ C.jump (C.column t r) Internal.Jump.Prefix.step z

def Truth : Prop := ∀ b : C.Real, ∃ t, C.Ranked (fun n => C.read b n = C.zero) t

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
