module

public import Idempotent_Ultrafilters.SatLaws

/-! # Finite laws of free-variable restriction and immediate subformulas -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace Tables

open Frame.RelFormula

def trim := Pure.bin Internal.SatLang.clip_pr
def node (k : ℕ) (a b : Pure) := pair (.num k) (pair a b)
def atomic (k : ℕ) :=
  let a := trim (node k x y) z
  and (eq (eval a x) (eval z x)) (eq (eval a y) (eval z y))

def againTest : FiniteTest := eq (trim x (trim x y)) (trim x y)
def negativeTest : FiniteTest := eq (trim x (trim (pair (.num 3) x) y)) (trim x y)
def bothTest : FiniteTest := and (eq (trim x (trim (node 4 x y) z)) (trim x z))
    (eq (trim y (trim (node 4 x y) z)) (trim y z))
def quantifyTest : FiniteTest := eq (trim y (put (trim (node 5 x y) z) x w)) (trim y (put z x w))
def atomicEqTest : FiniteTest := atomic 0
def atomicLtTest : FiniteTest := atomic 1
def predicateTest : FiniteTest := imp (or (eq x (.num 2)) (le (.num 6) x))
    (eq (eval (trim (pair x y) z) y) (eval z y))
def negBeforeTest : FiniteTest := lt x (pair (.num 3) x)
def bothBeforeTest : FiniteTest := and (lt x (node 4 x y)) (lt y (node 4 x y))
def quantBeforeTest : FiniteTest := lt y (node 5 x y)

structure Domain (C : Carrier) : Prop where
  again : FiniteTest.Valid C againTest
  negative : FiniteTest.Valid C negativeTest
  both : FiniteTest.Valid C bothTest
  quantify : FiniteTest.Valid C quantifyTest
  atomicEq : FiniteTest.Valid C atomicEqTest
  atomicLt : FiniteTest.Valid C atomicLtTest
  predicate : FiniteTest.Valid C predicateTest
  negBefore : FiniteTest.Valid C negBeforeTest
  bothBefore : FiniteTest.Valid C bothBeforeTest
  quantBefore : FiniteTest.Valid C quantBeforeTest

end Tables

namespace Frame

variable {indexed : Bool}

class DomainLaws (C : Frame indexed) : Prop where
  laws : indexed = false → Tables.Domain C.toCarrier

instance (C : Frame) : C.DomainLaws where
  laws := by simp

theorem domainRules (C : Frame false) [h : C.DomainLaws] : Tables.Domain C.toCarrier :=
  h.laws rfl

end Frame

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
