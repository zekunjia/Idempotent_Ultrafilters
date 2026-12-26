module

public import Idempotent_Ultrafilters.ProgramArithmeticBase

/-! # Standard meanings of the elementary and square-pair programs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

@[simp] theorem std_zero : standard.zero = 0 := rfl
@[simp] theorem std_one : standard.one = 1 := rfl
@[simp] theorem std_succ (n : ℕ) : standard.succ n = n + 1 := rfl

@[simp] theorem std_previous (n : ℕ) : standard.previous n = n.pred := by
  cases n with
  | zero => exact standard.prev_zero
  | succ n => exact standard.prev_succ n

@[simp] theorem std_plus (x y : ℕ) : standard.plus x y = x + y := by
  induction y with
  | zero => exact standard.plus_zero _
  | succ y ih => rw [← std_succ y,standard.plus_succ,ih]; rfl

@[simp] theorem std_minus (x y : ℕ) : standard.minus x y = x - y := by
  induction y with
  | zero => exact standard.minus_zero _
  | succ y ih => rw [← std_succ y,standard.minus_succ,ih,std_previous,std_succ,Nat.pred_eq_sub_one,Nat.sub_sub]

@[simp] theorem std_times (x y : ℕ) : standard.times x y = x * y := by
  induction y with
  | zero => exact standard.times_zero _
  | succ y ih => rw [← std_succ y,standard.times_succ,ih,std_plus]; rfl

@[simp] theorem std_le (x y : ℕ) : standard.Le x y ↔ x ≤ y := by
  simp only [Model.Le,std_minus,std_zero,Nat.sub_eq_zero_iff_le]

@[simp] theorem std_lt (x y : ℕ) : standard.Lt x y ↔ x < y := by
  rw [Model.Lt,std_le,not_le]

@[simp] theorem std_branch (z x y : ℕ) :
    standard.branch z x y = if z = 0 then x else y := by
  split
  · subst z; exact standard.branch_zero _ _
  · exact standard_arithmetic.branch_ne (by assumption) _ _

@[simp] theorem std_pair (i j : ℕ) : standard.pair i j = Nat.pair i j := by
  rw [standard.pair_eq,Nat.pair]
  simp only [std_branch,std_minus,std_times,std_plus,Nat.sub_eq_zero_iff_le,← not_lt,ite_not]

@[simp] theorem std_left (n : ℕ) : standard.left n = n.unpair.1 := by
  have e := standard_arithmetic.left_pair n.unpair.1 n.unpair.2
  rw [std_pair,Nat.pair_unpair] at e
  exact e

@[simp] theorem std_right (n : ℕ) : standard.right n = n.unpair.2 := by
  have e := standard_arithmetic.right_pair n.unpair.1 n.unpair.2
  rw [std_pair,Nat.pair_unpair] at e
  exact e

@[simp] theorem std_min (x y : ℕ) : standard.minimum x y = Min.min x y := by
  simp only [standard.min_eq,std_branch,std_minus,Nat.sub_eq_zero_iff_le]
  split
  · exact (min_eq_left ‹_›).symm
  · exact (min_eq_right (by omega)).symm

@[simp] theorem std_max (x y : ℕ) : standard.maximum x y = Max.max x y := by
  simp only [standard.max_eq,std_branch,std_minus,Nat.sub_eq_zero_iff_le]
  split
  · exact (max_eq_right ‹_›).symm
  · exact (max_eq_left (by omega)).symm

@[simp] theorem std_bar (x : ℕ) : standard.bar x = 1 - x := by rw [standard.bar_eq,std_minus,std_one]

@[simp] theorem std_sign (x : ℕ) : standard.sign x = Min.min x 1 := by
  rw [standard.sign_eq,std_min,std_one]

@[simp] theorem std_pick (z i : ℕ) :
    standard.pick z i = if i = 0 then z.unpair.1 else z.unpair.2 := by
  rw [standard.pick_eq,std_branch,std_left,std_right]

end Idempotent_Ultrafilters.Higher.PRCode
