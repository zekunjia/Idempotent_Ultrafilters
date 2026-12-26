module

public import Idempotent_Ultrafilters.ProgramArithmeticWord
public import Idempotent_Ultrafilters.ProgramArithmeticStandard
public import Idempotent_Ultrafilters.LambdaWord

/-! # Agreement with the standard finite-word operations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

open Lambda.Henkin
open Lambda.Henkin.Word (word code)

theorem std_code_cons (b : Bool) (w : Internal.Word) :
    code (b :: w) = standard.push bits b.toNat (code w) := by
  rw [Word.code_cons,standard.bit_push,std_succ,std_plus,std_plus,two_mul]

theorem std_code_length (w : Internal.Word) : standard.len (code w) = w.length := by
  have h := standard_arithmetic
  change standard.length bits _ = _
  induction w with
  | nil => exact h.bit_lists.length_zero h
  | cons b w ih =>
    have a : standard.Le b.toNat standard.one := by rw [std_le,std_one]; cases b <;> decide
    rw [std_code_cons,h.bit_lists.length_push h a,ih,std_succ,List.length_cons]

theorem std_code_bit (w : Internal.Word) (i : ℕ) :
    standard.bit (code w) i = (w.getI i).toNat := by
  have h := standard_arithmetic
  change standard.read bits _ _ = _
  induction w generalizing i with
  | nil =>
    rw [h.bit_lists.outside h (by change standard.Le (standard.len standard.zero) i
                                  rw [h.empty_length]; exact h.zero_le _)]
    rw [List.getI_eq_getElem?_getD,List.getElem?_eq_none (by simp)]; rfl
  | cons b w ih =>
    have a : standard.Le b.toNat standard.one := by rw [std_le,std_one]; cases b <;> decide
    rw [std_code_cons]
    cases i with
    | zero =>
      rw [standard.read_eq,← std_zero,standard.skip_zero,h.bit_lists.head_push a]; rfl
    | succ i =>
      rw [← std_succ,h.bit_lists.read_push h a,ih]; rfl

@[simp] theorem std_len (x : ℕ) : standard.len x = Word.length x := by
  simpa only [Word.code_word,Word.length] using std_code_length (word x)

@[simp] theorem std_bit (x i : ℕ) : standard.bit x i = Word.bit x i := by
  simpa only [Word.code_word,Word.bit] using std_code_bit (word x) i

@[simp] theorem std_diff (x y : ℕ) : standard.diff x y = Word.diff x y := by
  have h := standard_arithmetic
  let p := fun i => !(Word.bit x i == Word.bit y i)
  let l := List.range (Word.length x)
  change standard.diff x y = l.findIdx p
  apply Nat.le_antisymm
  · by_contra! d
    have a := h.before_diff ((std_lt ..).mpr d)
    rw [std_bit,std_bit] at a
    have b : standard.diff x y ≤ l.length :=
      by simpa only [std_le,std_len,l,List.length_range] using h.diff_bound x y
    have t := List.findIdx_getElem (w := lt_of_lt_of_le d b)
    simp [p,l,a] at t
  by_contra! d
  have a := List.not_of_lt_findIdx d
  have b : Word.bit x (standard.diff x y) = Word.bit y (standard.diff x y) :=
    by simpa [p,l] using a
  have e : standard.diff x y < l.length := lt_of_lt_of_le d List.findIdx_le_length
  rw [show l.length = standard.len x by simp [l]] at e
  rcases h.diff_cases x y with c|c
  · omega
  exact c.2 (by rw [std_bit,std_bit,b])

@[simp] theorem std_extendsB (x y : ℕ) : standard.extendsB x y = Word.extendsB x y := by
  have h := standard_arithmetic
  by_cases d : standard.extendsB x y = standard.zero
  · have a := (h.prefix_iff ..).mp d
    rw [d,std_zero,Word.extendsB,ite_eq_left (by simpa only [std_le,std_len,std_diff] using a)]
  have a : ¬ (Word.length x ≤ Word.length y ∧ Word.diff x y = Word.length x) := by
    intro a
    apply d
    rw [h.prefix_iff,std_le,std_len,std_len,std_diff]
    exact a
  rw [Word.extendsB,ite_eq_right a]
  exact (h.small_cases (show standard.Le (standard.extendsB x y) standard.one by
    rw [standard.extendsB_eq]; exact h.sign_bound _)).resolve_left d

@[simp] theorem std_flip (k x : ℕ) : standard.flip k x = Word.flip k x := by
  have h := standard_arithmetic
  apply h.bit_lists.ext h
  · change standard.len _ = standard.len _
    rw [h.flip_len,std_len,std_len,Word.flip_length]
  intro i hi
  change standard.Lt i (standard.len (standard.flip k x)) at hi
  rw [h.flip_len] at hi
  change standard.bit _ i = standard.bit _ i
  have r := hi
  rw [std_lt,std_len] at r
  rw [h.flip_bit k hi,std_branch,std_minus,std_bar,std_bit,std_bit,Word.flip_bit _ _ _ r]
  simp only [Nat.sub_eq_zero_iff_le,← not_lt,ite_not]

theorem extend_read (x y i : ℕ) :
    Word.bit (Word.extend x y) i = Word.bit x i := by
  rw [Word.bit,Word.bit,Word.extend,Word.word_code,List.getI_eq_getElem?_getD,
    List.getI_eq_getElem?_getD]
  by_cases hi : i < (word x).length
  · rw [List.getElem?_append_left hi]
  rw [List.getElem?_append_right (le_of_not_gt hi),List.getElem?_eq_none (le_of_not_gt hi),
    List.getElem?_map]
  cases (List.range (y+1))[i - (word x).length]? <;> rfl

@[simp] theorem std_extend (x y : ℕ) : standard.extend x y = Word.extend x y := by
  have h := standard_arithmetic
  apply h.bit_lists.ext h
  · change standard.len _ = standard.len _
    rw [h.extend_len,std_plus,std_len,std_len,std_succ,Word.length,Word.length,
      Word.extend,Word.word_code,List.length_append,List.length_map,List.length_range]
  intro i hi
  change standard.bit _ i = standard.bit _ i
  rw [h.extend_bit x y hi,std_bit,std_bit,extend_read]

end Idempotent_Ultrafilters.Higher.PRCode
