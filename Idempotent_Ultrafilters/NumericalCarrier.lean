module

public import Idempotent_Ultrafilters.LambdaArithmetic

/-! # Numerical carriers and finite relation syntax -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

/-- No application of a functional to a varying real is assumed to be
represented by a real. Only the displayed low-type operations are needed. -/
structure Carrier where
  Num : Type
  Real : Type
  Functional : Type
  read : Real → Num → Num
  answer : Functional → Real → Num
  zero : Num
  succ : Num → Num
  unary : ∀ {f : ℕ → ℕ}, Primrec f → Num → Num
  binary : ∀ {f : ℕ → ℕ → ℕ}, Primrec₂ f → Num → Num → Num

namespace Carrier

variable (C : Carrier)

def «calc» (x : ℕ → C.Num) : Pure → C.Num
  | .var i => x i
  | .zero => C.zero
  | .succ p => C.succ («calc» x p)
  | .prim h p => C.unary h («calc» x p)
  | .bin h p q => C.binary h («calc» x p) («calc» x q)

def Realizes (x : C.Num → C.Num) := ∃ a : C.Real, ∀ i, C.read a i = x i

end Carrier

namespace Frame

inductive RelFormula where
  | eq (a b : Pure)
  | neg (p : RelFormula)
  | and (p q : RelFormula)
  | or (p q : RelFormula)
  | imp (p q : RelFormula)
  | iff (p q : RelFormula)

namespace RelFormula

def val (x : ℕ → ℕ) : RelFormula → Prop
  | .eq a b => a.val x = b.val x
  | .neg p => ¬ p.val x
  | .and p q => p.val x ∧ q.val x
  | .or p q => p.val x ∨ q.val x
  | .imp p q => p.val x → q.val x
  | .iff p q => p.val x ↔ q.val x

end RelFormula

end Frame

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
