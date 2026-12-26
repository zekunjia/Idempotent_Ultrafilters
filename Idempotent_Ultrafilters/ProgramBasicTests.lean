module

public import Idempotent_Ultrafilters.ProgramIdentities

/-! # Derivation of the arithmetic part of the numerical tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda Lambda.Henkin

namespace Vocabulary.Implements

open Tables

variable {V : Vocabulary} {C : Carrier} {M : Model C.Num} (h : V.Implements C M) (k : V.Core)

include h k

theorem basic_tests (a : M.Arithmetic) :
    ∀ p ∈ Tables.tests.take 22, FiniteTest.Valid C p := by
  change ∀ p ∈ [injectiveTest,positiveTest,unarySuccTest,maxZeroTest,barZeroTest,eqZeroTest,
    minOneTest,minYesTest,minBoundTest,barBoundTest,leftTest,rightTest,
    surjTest,orderTest,leastTest,ltSuccTest,succLeTest,splitTest,transTest,
    predecessorTest,pickLeftTest,pickRightTest], FiniteTest.Valid C p
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    injectiveTest,positiveTest,unarySuccTest,maxZeroTest,barZeroTest,eqZeroTest,
    minOneTest,minYesTest,minBoundTest,barBoundTest,leftTest,rightTest,surjTest,
    orderTest,leastTest,ltSuccTest,succLeTest,splitTest,transTest,predecessorTest,
    pickLeftTest,pickRightTest,is0,nz,le,lt,minn,maxx,Tables.bar,Tables.sign,Tables.pair,fst,snd,Tables.pick,
    Search.ppick,Pure.pair,x,y,z,Tables.one,s,O,Tables.sub,FiniteTest.Valid,FiniteTest.holds,
    FiniteTest.withValues,Carrier.calc,FiniteTest.args,h.zero,h.succ,h.as_succ k,
    h.as_pred k,h.as_bar k,h.as_sign k,h.as_left k,h.as_right k,h.as_sub k,h.as_min k,
    h.as_max k,h.as_pair k,h.as_pick k]
  refine ⟨fun _ _ _ _ e => a.injective e,fun _ _ _ _ => a.positive,trivial,
    fun x y _ _ => a.max_zero x y,fun x _ _ _ => a.bar_iff x,?_,fun x _ _ _ => a.sign_iff x,
    fun _ _ _ _ => a.sign_nonzero,fun x _ _ _ => a.sign_bound x,fun x _ _ _ => a.bar_bound x,
    fun x y _ _ => a.left_pair x y,fun x y _ _ => a.right_pair x y,
    fun x _ _ _ => a.pair_left_right x,fun x y _ _ => a.total x y,fun x _ _ _ => a.zero_le x,
    fun x _ _ _ => a.lt_succ x,fun x y _ _ => a.succ_le x y,fun _ _ _ _ => a.split,
    fun _ _ _ _ => a.trans,fun x _ _ _ => M.prev_succ x,?_,fun x y _ _ => a.pick_right x y⟩
  · intro i j _ _
    exact ⟨fun e => a.antisymm e.1 e.2,fun e => e ▸ ⟨a.le_self _,a.le_self _⟩⟩
  · rintro i j _ _ rfl
    exact a.pick_left i j

end Vocabulary.Implements

end Idempotent_Ultrafilters.Higher.PRCode
