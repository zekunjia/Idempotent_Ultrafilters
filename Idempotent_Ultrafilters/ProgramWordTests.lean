module

public import Idempotent_Ultrafilters.ProgramHistoryTests
public import Idempotent_Ultrafilters.ProgramArithmeticWordStd

/-! # All elementary tests from arithmetic programs and induction -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda Lambda.Henkin Internal

namespace Vocabulary

def word2 : List (PRCode 2) := [bit,diff,extendsB,flip,extend]

structure WordOps (V : Vocabulary) : Prop extends V.HistoryOps where
  length : PRCode.len ∈ V.unary
  words : word2 ⊆ V.binary

namespace Implements

variable {V : Vocabulary} {C : Carrier} {M : Model C.Num} (h : V.Implements C M)
    (k : V.WordOps)

include h k

theorem as_len : C.unary Word.length_pr = M.len :=
  h.use1 _ k.length (funext std_len)

theorem as_bit : C.binary Word.bit_pr = M.bit :=
  h.use2 _ (x := PRCode.bit) (k.words (by simp [word2]))
    (funext fun x => funext (std_bit x))

theorem as_diff : C.binary Word.diff_pr = M.diff :=
  h.use2 _ (x := PRCode.diff) (k.words (by simp [word2]))
    (funext fun x => funext (std_diff x))

theorem as_extendsB : C.binary Word.extendsB_pr = M.extendsB :=
  h.use2 _ (x := PRCode.extendsB) (k.words (by simp [word2]))
    (funext fun x => funext (std_extendsB x))

theorem as_flip : C.binary Word.flip_pr = M.flip :=
  h.use2 _ (x := PRCode.flip) (k.words (by simp [word2]))
    (funext fun x => funext (std_flip x))

theorem as_extend : C.binary Word.extend_pr = M.extend :=
  h.use2 _ (x := PRCode.extend) (k.words (by simp [word2]))
    (funext fun x => funext (std_extend x))

open Tables

theorem word_tests (a : M.Arithmetic) :
    ∀ p ∈ Tables.tests.drop 24, FiniteTest.Valid C p := by
  change ∀ p ∈ [emptyLengthTest,bitBoundTest,prefixLenTest,prefixBitTest,
    prefixWitnessTest,flipTwiceTest,flipLenTest,flipBeforeTest,
    flipAfterTest,extendTest], FiniteTest.Valid C p
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    emptyLengthTest,bitBoundTest,prefixLenTest,prefixBitTest,prefixWitnessTest,
    flipTwiceTest,flipLenTest,flipBeforeTest,flipAfterTest,extendTest,Tables.len,Tables.bit,Tables.diff,Tables.flip,Tables.ext,Tables.pre,
    Tables.is0,Tables.one,Tables.s,Tables.O,Tables.x,Tables.y,Tables.z,Tables.le,
    Tables.lt,Tables.sub,Tables.bar,FiniteTest.Valid,FiniteTest.holds,FiniteTest.withValues,
    Carrier.calc,FiniteTest.args,h.zero,h.succ,h.as_sub k.toCore,h.as_bar k.toCore,
    h.as_len k,h.as_bit k,h.as_diff k,h.as_extendsB k,h.as_flip k,h.as_extend k]
  exact ⟨fun _ _ _ _ => a.empty_length,fun x y _ _ => a.bit_bound x y,fun _ _ _ _ => a.prefix_len,
    fun _ _ _ _ => a.prefix_bit,fun _ _ _ _ => a.prefix_witness,
    fun x y _ _ => a.flip_twice x y,fun x y _ _ => a.flip_len x y,
    fun _ _ _ _ => a.flip_before,fun _ _ _ _ => a.flip_after,fun x y _ _ => a.extend_spec x y⟩

theorem base_tests (a : M.Arithmetic) : Tables.Base C := by
  apply (Tables.valid_tests C).mp
  rw [← List.take_append_drop 24 Tables.tests,List.forall_mem_append]
  exact ⟨h.first_tests k.toHistoryOps a,h.word_tests k a⟩

end Implements
end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
