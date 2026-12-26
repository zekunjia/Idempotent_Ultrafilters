module

public import Idempotent_Ultrafilters.FcFiniteTestList
public import Idempotent_Ultrafilters.SatLaws

/-! # Closed presentations of the assignment and term-evaluation tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Tables

open Internal

def syntaxTests : List FiniteTest :=
  [writeEqTest, writeNeTest, variableEqTest, zeroEqTest, successorEqTest, sumEqTest,
    productEqTest, pairGraphTest]

theorem valid_syntaxTests (C : Carrier) :
    (∀ p ∈ syntaxTests, FiniteTest.Valid C p) ↔ Syntax C := by
  simp only [syntaxTests,List.forall_mem_cons]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,_⟩
    exact ⟨a,b,c,d,e,f,g,h⟩
  · intro s
    exact ⟨s.writeEq,s.writeNe,s.variableEq,s.zeroEq,s.successorEq,s.sumEq,s.productEq,
      s.pairGraph,List.forall_mem_nil _⟩

theorem standard_syntaxTests : ∀ p ∈ syntaxTests, FiniteTest.Standard p := by
  simp only [syntaxTests,List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,List.forall_mem_nil _⟩ <;> intro a b c d
  · change SatLang.read (SatLang.write (Nat.unpair (Nat.pair a b)).1
      (Nat.unpair (Nat.pair a b)).2 c) b = c
    simp only [Nat.unpair_pair,SatLang.read_write,ite_true]
  · change d ≠ b → SatLang.read (SatLang.write (Nat.unpair (Nat.pair a b)).1
      (Nat.unpair (Nat.pair a b)).2 c) d = SatLang.read a d
    intro h
    simp only [Nat.unpair_pair,SatLang.read_write,ite_eq_right h]
  · exact SatLang.termVal_var a b
  · exact SatLang.termVal_zero a
  · exact SatLang.termVal_succ a b
  · exact SatLang.termVal_add a b c
  · exact SatLang.termVal_mul a b c
  · change (¬ (b - a ≠ 0 ∧ b*b + a ≠ c)) ∧ (¬ (¬ b - a ≠ 0 ∧ a*a + a + b ≠ c)) ↔
      Nat.pair a b = c
    unfold Nat.pair
    split <;> omega

def fcSyntax : Fc.Form [] := FiniteTest.fcList syntaxTests

def lambdaSyntax : Form [] := FiniteTest.lambdaList syntaxTests

theorem standard_fcSyntax (e : Fc.Env []) : fcSyntax.holds e :=
  (FiniteTest.standard_fcList syntaxTests e).mpr standard_syntaxTests

theorem standard_lambdaSyntax : lambdaSyntax.holds () :=
  (FiniteTest.standard_lambdaList syntaxTests).mpr standard_syntaxTests

theorem holds_fcSyntax {rules : Fc.ArithmeticRules} (C : Fc.Henkin.Chain rules) :
    C.Holds C.emptyAssignment fcSyntax ↔ Syntax C.carrier :=
  (FiniteTest.holds_fcList C syntaxTests).trans (valid_syntaxTests C.carrier)

theorem holds_lambdaSyntax {rules : ArithmeticRules} (C : Chain rules) :
    C.Holds C.emptyAssignment lambdaSyntax ↔ Syntax C.frameCarrier :=
  (FiniteTest.holds_lambdaList C syntaxTests).trans (valid_syntaxTests C.frameCarrier)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Tables
