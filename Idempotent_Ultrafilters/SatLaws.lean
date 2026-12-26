module

public import Idempotent_Ultrafilters.NumericalFrame
public import Idempotent_Ultrafilters.NumericalPure

/-! # Eight numerical tests for formulas and assignment slots -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Internal

namespace Frame

theorem writePr : Primrec₂ (fun z m : ℕ => SatLang.write z.unpair.1 z.unpair.2 m) :=
  (SatLang.write_pr (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd).to₂

end Frame

namespace Tables

open Frame.RelFormula

def put (a b c : Pure) := Pure.bin Frame.writePr (pair a b) c
def eval := Pure.bin SatLang.termVal_pr
def add := Pure.bin Primrec.nat_add
def mul := Pure.bin Primrec.nat_mul

def writeEqTest : FiniteTest := eq (entry (put x y z) y) z
def writeNeTest : FiniteTest := imp (neg (eq w y)) (eq (entry (put x y z) w) (entry x w))
def variableEqTest : FiniteTest := eq (eval x (.prim SatLang.var_pr y)) (entry x y)
def zeroEqTest : FiniteTest := eq (eval x (.num SatLang.zero)) O
def successorEqTest : FiniteTest := eq (eval x (.prim SatLang.succ_pr y)) (s (eval x y))
def sumEqTest : FiniteTest := eq (eval x (.bin SatLang.add_pr y z)) (add (eval x y) (eval x z))
def productEqTest : FiniteTest := eq (eval x (.bin SatLang.mul_pr y z)) (mul (eval x y) (eval x z))
def pairGraphTest : FiniteTest := iff (and (neg (and (lt x y) (neg (eq (add (mul y y) x) z))))
    (neg (and (neg (lt x y)) (neg (eq (add (add (mul x x) x) y) z))))) (eq (pair x y) z)

structure Syntax (C : Carrier) : Prop where
  writeEq : FiniteTest.Valid C writeEqTest
  writeNe : FiniteTest.Valid C writeNeTest
  variableEq : FiniteTest.Valid C variableEqTest
  zeroEq : FiniteTest.Valid C zeroEqTest
  successorEq : FiniteTest.Valid C successorEqTest
  sumEq : FiniteTest.Valid C sumEqTest
  productEq : FiniteTest.Valid C productEqTest
  pairGraph : FiniteTest.Valid C pairGraphTest

end Tables

namespace Frame

variable {indexed : Bool}

class SyntaxLaws (C : Frame indexed) : Prop where
  laws : indexed = false → Tables.Syntax C.toCarrier

instance (C : Frame) : C.SyntaxLaws where
  laws := by simp

theorem syntaxRules (C : Frame false) [h : C.SyntaxLaws] : Tables.Syntax C.toCarrier :=
  h.laws rfl

theorem numeral_injective (C : Frame indexed) : Function.Injective C.numeral := by
  intro m
  induction m with
  | zero =>
    rintro (_|n) h
    · rfl
    · exact (C.succ_ne_zero _ h.symm).elim
  | succ m ih =>
    rintro (_|n) h
    · exact (C.succ_ne_zero _ h).elim
    · exact congrArg Nat.succ (ih (C.succ_injective h))

end Frame

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
