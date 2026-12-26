module

public import Idempotent_Ultrafilters.NumericalTables

/-!
# The finite basis of numerical tests

All tests are checked on ordinary natural numbers using the computations
of the corresponding numerical operations.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Tables

def tests : List FiniteTest :=
  [injectiveTest, positiveTest, unarySuccTest, maxZeroTest, barZeroTest, eqZeroTest,
    minOneTest, minYesTest, minBoundTest, barBoundTest, leftTest, rightTest, surjTest,
    orderTest, leastTest, ltSuccTest, succLeTest, splitTest, transTest, predecessorTest,
    pickLeftTest, pickRightTest, histEqTest, histNeTest, emptyLengthTest, bitBoundTest,
    prefixLenTest, prefixBitTest, prefixWitnessTest, flipTwiceTest, flipLenTest,
    flipBeforeTest, flipAfterTest, extendTest]

theorem valid_tests (C : Carrier) :
    (∀ p ∈ tests, FiniteTest.Valid C p) ↔ Base C := by
  simp only [tests,List.forall_mem_cons]
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, _⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34⟩
  · intro b
    exact ⟨b.injective, b.positive, b.unarySucc, b.maxZero, b.barZero, b.eqZero, b.minOne, b.minYes,
      b.minBound, b.barBound, b.left, b.right, b.surj, b.order, b.least, b.ltSucc, b.succLe,
      b.split, b.trans, b.predecessor, b.pickLeft, b.pickRight, b.histEq, b.histNe,
      b.emptyLength, b.bitBound, b.prefixLen, b.prefixBit, b.prefixWitness, b.flipTwice,
      b.flipLen, b.flipBefore, b.flipAfter, b.extend, List.forall_mem_nil _⟩

theorem standard_tests : ∀ p ∈ tests, FiniteTest.Standard p := by
  simp only [tests,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> intro a b c d
  · exact Nat.succ.inj
  · change a ≠ 0 → min a 1 = 1
    omega
  · rfl
  · change max a b = 0 ↔ a = 0 ∧ b = 0
    omega
  · change 1 - a = 0 ↔ a ≠ 0
    omega
  · change a - b = 0 ∧ b - a = 0 ↔ a = b
    omega
  · change min a 1 = 0 ↔ a = 0
    omega
  · change a ≠ 0 → min a 1 = 1
    omega
  · change min a 1 - 1 = 0
    omega
  · change (1 - a) - 1 = 0
    omega
  · exact congrArg Prod.fst (Nat.unpair_pair a b)
  · exact congrArg Prod.snd (Nat.unpair_pair a b)
  · exact Nat.pair_unpair a
  · change a - b = 0 ∨ b - a = 0
    omega
  · exact Nat.zero_sub a
  · change a.succ - a ≠ 0
    omega
  · change a.succ - b = 0 ↔ b - a ≠ 0
    omega
  · change a - b.succ = 0 → a - b = 0 ∨ a = b.succ
    omega
  · change a - b = 0 → b - c = 0 → a - c = 0
    omega
  · rfl
  · change c = 0 → Search.pickValue (Nat.pair a b) c = a
    intro h
    simp only [Search.pickValue, Nat.unpair_pair,ite_eq_left h]
  · change c ≠ 0 → Search.pickValue (Nat.pair a b) c = b
    intro h
    simp only [Search.pickValue, Nat.unpair_pair,ite_eq_right h]
  · change History.entry (History.put a (Nat.pair b c)) b = c
    simp only [History.entry,History.put,Nat.unpair_pair,Internal.SatLang.read_write,ite_true]
  · change d ≠ b → History.entry (History.put a (Nat.pair b c)) d = History.entry a d
    intro h
    simp only [History.entry,History.put,Nat.unpair_pair,Internal.SatLang.read_write,ite_eq_right h]
  · rfl
  · exact Nat.sub_eq_zero_of_le (Word.bit_le a b)
  · exact fun eq => Nat.sub_eq_zero_of_le ((Word.extendsB_iff a b).mp eq).1
  · change Word.extendsB a b = 0 → Word.length a - c ≠ 0 → Word.bit a c = Word.bit b c
    intro valid lt
    exact ((Word.extendsB_iff a b).mp valid).2 _ (by omega)
  · change Word.length a - Word.length b = 0 → Word.extendsB a b ≠ 0 →
      Word.length a - Word.diff a b ≠ 0 ∧
      Word.bit a (Word.diff a b) ≠ Word.bit b (Word.diff a b)
    intro le bad
    obtain ⟨lt,ne⟩ := Word.diff_spec a b (by omega) bad
    exact ⟨by omega,ne⟩
  · exact Word.flip_twice a b
  · exact Word.flip_length a b
  · change Word.length b - c ≠ 0 → a - c ≠ 0 → Word.bit (Word.flip a b) c = Word.bit b c
    intro lt before
    rw [Word.flip_bit _ _ _ (by omega),ite_eq_left (by omega)]
  · change Word.length b - c ≠ 0 → ¬ a - c ≠ 0 →
      Word.bit (Word.flip a b) c = 1 - Word.bit b c
    intro lt after
    rw [Word.flip_bit _ _ _ (by omega),ite_eq_right (by omega)]
  · change Word.extendsB a (Word.extend a b) = 0 ∧ Word.length (Word.extend a b) - b ≠ 0
    obtain ⟨eq,lt⟩ := Word.extend_spec a b
    exact ⟨eq,by omega⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Tables
