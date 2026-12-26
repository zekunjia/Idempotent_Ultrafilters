module

public import Idempotent_Ultrafilters.FcFiniteTestList
public import Idempotent_Ultrafilters.SatDomainLaws

/-! # Closed presentations of the free-variable and subformula tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Tables

open Internal SatLang

def domainTests : List FiniteTest :=
  [againTest, negativeTest, bothTest, quantifyTest, atomicEqTest, atomicLtTest,
    predicateTest, negBeforeTest, bothBeforeTest, quantBeforeTest]

theorem valid_domainTests (C : Carrier) :
    (∀ p ∈ domainTests, FiniteTest.Valid C p) ↔ Domain C := by
  simp only [domainTests,List.forall_mem_cons]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,_⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j⟩
  · intro s
    exact ⟨s.again,s.negative,s.both,s.quantify,s.atomicEq,s.atomicLt,s.predicate,
      s.negBefore,s.bothBefore,s.quantBefore,List.forall_mem_nil _⟩

private theorem atomic_ok (k : ℕ) (h : ∀ a b, vars (Nat.pair k (Nat.pair a b)) =
    termVars a ++ termVars b) : FiniteTest.Standard (atomic k) := by
  intro a b c d
  simp only [atomic,node,pair,Pure.val_pair,Pure.val_num,Frame.RelFormula.val,
    eval,trim,Pure.val]
  change termVal (clip (Nat.pair k (Nat.pair a b)) c) a = termVal c a ∧
    termVal (clip (Nat.pair k (Nat.pair a b)) c) b = termVal c b
  constructor <;> apply termVal_congr <;> intro j hj <;> apply read_clip <;> simp [h,hj]

theorem standard_domainTests : ∀ p ∈ domainTests, FiniteTest.Standard p := by
  simp only [domainTests,List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,atomic_ok 0 vars_eqn,atomic_ok 1 vars_less,?_,?_,?_,?_,
    List.forall_mem_nil _⟩ <;> intro a b c d
  · exact clip_self a b
  · exact clip_neg (p := a) b
  · exact ⟨clip_left (p := a) (q := b) c,clip_right (p := a) (q := b) c⟩
  · change clip b (write (Nat.pair (clip (quant a b) c) a).unpair.1 (Nat.pair (clip (quant a b) c) a).unpair.2 d) =
      clip b (write (Nat.pair c a).unpair.1 (Nat.pair c a).unpair.2 d)
    simp only [Nat.unpair_pair,clip_quant]
  · change a = 2 ∨ 6 - a = 0 → termVal (clip (Nat.pair a b) c) b = termVal c b
    intro tag
    apply termVal_congr
    intro j hj
    apply read_clip
    rwa [vars_default _ _ (by omega)]
  · exact Nat.ne_of_gt (Nat.sub_pos_of_lt (Jump.Prefix.operand a (k := 3) (by decide)))
  · exact ⟨Nat.ne_of_gt (Nat.sub_pos_of_lt (operand_left a b (k := 4) (by decide))),
      Nat.ne_of_gt (Nat.sub_pos_of_lt (operand_right a b (k := 4) (by decide)))⟩
  · exact Nat.ne_of_gt (Nat.sub_pos_of_lt (operand_right a b (k := 5) (by decide)))

def fcDomain : Fc.Form [] := FiniteTest.fcList domainTests

def lambdaDomain : Form [] := FiniteTest.lambdaList domainTests

theorem standard_fcDomain (e : Fc.Env []) : fcDomain.holds e :=
  (FiniteTest.standard_fcList domainTests e).mpr standard_domainTests

theorem standard_lambdaDomain : lambdaDomain.holds () :=
  (FiniteTest.standard_lambdaList domainTests).mpr standard_domainTests

theorem holds_fcDomain {rules : Fc.ArithmeticRules} (C : Fc.Henkin.Chain rules) :
    C.Holds C.emptyAssignment fcDomain ↔ Domain C.carrier :=
  (FiniteTest.holds_fcList C domainTests).trans (valid_domainTests C.carrier)

theorem holds_lambdaDomain {rules : ArithmeticRules} (C : Chain rules) :
    C.Holds C.emptyAssignment lambdaDomain ↔ Domain C.frameCarrier :=
  (FiniteTest.holds_lambdaList C domainTests).trans (valid_domainTests C.frameCarrier)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Tables
