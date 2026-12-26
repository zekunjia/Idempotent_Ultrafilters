module

public import Idempotent_Ultrafilters.ProgramDepth
public import Idempotent_Ultrafilters.NumericalTableTree

/-! # Remaining-height arithmetic and the eight tree tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda Lambda.Henkin

namespace Vocabulary

structure TreeOps (V : Vocabulary) : Prop extends V.SyntaxOps where
  depth : PRCode.depth ∈ V.unary
  child : PRCode.child ∈ V.binary

namespace Implements

variable {V : Vocabulary} {C : Carrier} {M : Model C.Num} (h : V.Implements C M)
    (k : V.TreeOps)

include h k

theorem as_depth : C.unary Frame.VarTree.depth_pr = M.depth :=
  h.use1 _ k.depth (funext std_depth)

theorem as_child : C.binary FixedTree.child_pr = M.child :=
  h.use2 _ k.child (funext fun x => funext (std_child x))

open Tables

theorem tree_tests (a : M.Arithmetic) : Tables.Tree C := by
  apply (valid_treeTests C).mp
  simp only [treeTests,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,rootLevelTest,childLevelTest,addZeroTest,zeroAddTest,remainingTest,
    belowTest,shiftTest,lowerTest,Tables.level,Tables.add,Tables.sub,Tables.lt,Tables.le,
    Tables.is0,Tables.x,Tables.y,Tables.z,Tables.O,Tables.s,FiniteTest.Valid,FiniteTest.holds,
    FiniteTest.withValues,Carrier.calc,FiniteTest.args,h.zero,h.succ,h.as_depth k,h.as_child k,
    h.as_add k.toCore,h.as_sub k.toCore]
  refine ⟨fun _ _ _ _ => a.depth_zero,fun x i _ _ => a.depth_child x i,
    fun x _ _ _ => M.plus_zero x,fun x _ _ _ => a.zero_plus x,?_,?_,?_,?_⟩
  · rintro x y _ _ rfl
    exact a.plus_minus_left x y
  · rintro x y _ _ rfl
    rw [M.plus_succ]
    exact a.lt_of_le_of_lt (a.le_plus x y) (a.lt_succ _)
  · rintro x y _ _ rfl
    rw [a.succ_plus,M.plus_succ]
  · intro x y _ _ d
    rw [M.plus_succ,← a.succ_plus]
    exact a.restore ((a.succ_le x y).mpr d)

end Implements
end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
