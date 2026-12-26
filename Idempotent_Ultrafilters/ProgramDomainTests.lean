module

public import Idempotent_Ultrafilters.ProgramSyntaxTests
public import Idempotent_Ultrafilters.ProgramClipStandard
public import Idempotent_Ultrafilters.NumericalTableDomain

/-! # Derivation of the domain tests from the numerical programs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Vocabulary

open Lambda Lambda.Henkin Internal

structure DomainOps (V : Vocabulary) : Prop extends V.SyntaxOps where
  clip : PRCode.trim ∈ V.binary

namespace Implements

variable {V : Vocabulary} {C : Carrier} {M : Model C.Num} (h : V.Implements C M)
  (k : V.DomainOps)
include h k

theorem as_trim : C.binary SatLang.clip_pr = M.trim :=
  h.use2 _ (x := PRCode.trim) k.clip (funext fun p => funext (std_trim p))

open Tables

theorem domain_tests (a : M.Arithmetic) : Tables.Domain C := by
  apply (valid_domainTests C).mp
  simp only [domainTests,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,againTest,negativeTest,bothTest,quantifyTest,atomicEqTest,atomicLtTest,
    predicateTest,negBeforeTest,bothBeforeTest,quantBeforeTest,Tables.node,Tables.atomic,
    Tables.trim,Tables.put,Tables.eval,Tables.pair,Pure.pair,Tables.x,Tables.y,Tables.z,Tables.w,
    Tables.O,Tables.lt,Tables.le,Tables.is0,Tables.sub,FiniteTest.Valid,FiniteTest.holds,
    FiniteTest.withValues,Carrier.calc,FiniteTest.args,h.zero,h.as_num,h.as_trim k,
    h.as_write k.toSyntaxOps,h.as_pair k.toCore,h.as_tv k.toSyntaxOps,h.as_sub k.toCore,
    a.write_pair]
  refine ⟨fun p s _ _ => a.trim_self p s,fun p s _ _ => a.trim_neg p s,
    fun p q s _ => a.trim_both p q s,fun i p s m => a.trim_quant i p s m,
    fun t u s _ => a.tv_trim_binary (.inl rfl) t u s,
    fun t u s _ => a.tv_trim_binary (.inr rfl) t u s,
    fun j t s _ => a.tv_trim_pred j t s,?_,?_,?_⟩
  · exact fun x _ _ _ => a.operand x (show M.num 3 ≠ M.zero from a.nonzero _)
  · intro x y _ _
    have u := a.operand (M.pair x y) (show M.num 4 ≠ M.zero from a.nonzero _)
    exact ⟨a.lt_of_le_of_lt (a.pair_left_le x y) u,a.lt_of_le_of_lt (a.pair_right_le x y) u⟩
  intro x y _ _
  exact a.lt_of_le_of_lt (a.pair_right_le x y)
    (a.operand (M.pair x y) (show M.num 5 ≠ M.zero from a.nonzero _))

end Implements
end Idempotent_Ultrafilters.Higher.PRCode.Vocabulary
