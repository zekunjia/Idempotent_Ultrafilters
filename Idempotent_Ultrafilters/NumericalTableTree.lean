module

public import Idempotent_Ultrafilters.FcFiniteTestList
public import Idempotent_Ultrafilters.LambdaEnrichedDepth

/-! # Closed presentations of the address and remaining-height tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Tables

def treeTests : List FiniteTest :=
  [rootLevelTest, childLevelTest, addZeroTest, zeroAddTest, remainingTest, belowTest,
    shiftTest, lowerTest]

theorem valid_treeTests (C : Carrier) :
    (∀ p ∈ treeTests, FiniteTest.Valid C p) ↔ Tree C := by
  simp only [treeTests,List.forall_mem_cons]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,_⟩
    exact ⟨a,b,c,d,e,f,g,h⟩
  · intro t
    exact ⟨t.rootLevel,t.childLevel,t.addZero,t.zeroAdd,t.remaining,t.below,t.shift,
      t.lower,List.forall_mem_nil _⟩

theorem standard_treeTests : ∀ p ∈ treeTests, FiniteTest.Standard p := by
  simp only [treeTests,List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,List.forall_mem_nil _⟩ <;> intro a b c d
  · change Frame.VarTree.depth 0 = 0
    rw [Frame.VarTree.depth]
  · exact Frame.VarTree.depth_child a b
  · exact Nat.add_zero a
  · exact Nat.zero_add a
  · change a + b = c → c - a = b
    omega
  · change a + b.succ = c → c - a ≠ 0
    omega
  · change a + b.succ = c → a.succ + b = c
    omega
  · change b - a ≠ 0 → a + (b - a.succ).succ = b
    omega

def fcTree : Fc.Form [] := FiniteTest.fcList treeTests

def lambdaTree : Form [] := FiniteTest.lambdaList treeTests

theorem standard_fcTree (e : Fc.Env []) : fcTree.holds e :=
  (FiniteTest.standard_fcList treeTests e).mpr standard_treeTests

theorem standard_lambdaTree : lambdaTree.holds () :=
  (FiniteTest.standard_lambdaList treeTests).mpr standard_treeTests

theorem holds_fcTree {rules : Fc.ArithmeticRules} (C : Fc.Henkin.Chain rules) :
    C.Holds C.emptyAssignment fcTree ↔ Tree C.carrier :=
  (FiniteTest.holds_fcList C treeTests).trans (valid_treeTests C.carrier)

theorem holds_lambdaTree {rules : ArithmeticRules} (C : Chain rules) :
    C.Holds C.emptyAssignment lambdaTree ↔ Tree C.frameCarrier :=
  (FiniteTest.holds_lambdaList C treeTests).trans (valid_treeTests C.frameCarrier)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Tables
