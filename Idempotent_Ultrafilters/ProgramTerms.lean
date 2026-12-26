module

public import Idempotent_Ultrafilters.ProgramCourse

/-! # Arithmetic term evaluation by explicit course-of-values programs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

open scoped Classical

def evalOp : PRCode 3 :=
  let k : PRCode 3 := left.at1 (.get 1)
  let i : PRCode 3 := right.at1 (.get 1)
  let x := entry.at2 (.get 2) (left.at1 i)
  let y := entry.at2 (.get 2) (right.at1 i)
  ifEq k .zero (entry.at2 (.get 0) i)
    (ifEq k (num 2) (succ.at1 (entry.at2 (.get 2) i))
      (ifEq k (num 3) (add.at2 x y) (ifEq k (num 4) (mul.at2 x y) .zero)))

def tv := course evalOp

namespace Model

variable {A : Type} (M : Model A)

def tv := M.binary PRCode.tv

namespace Arithmetic

variable {M} (h : M.Arithmetic)
include h

theorem evalOp_eq (s t a : A) : M.ternary evalOp s t a =
    let k := M.left t
    let i := M.right t
    let x := M.entry a (M.left i)
    let y := M.entry a (M.right i)
    if k = M.zero then M.entry s i
    else if k = M.num 2 then M.succ (M.entry a i)
    else if k = M.num 3 then M.plus x y
    else if k = M.num 4 then M.times x y else M.zero := by
  unfold ternary evalOp
  simp only [h.run_ifEq,M.run_at1,M.run_at2,M.run_get,M.run_num,M.run_zero,M.unary_succ]
  rfl

theorem tv_pair (s k i : A) : M.tv s (M.pair k i) =
    if k = M.zero then M.entry s i
    else if k = M.num 2 then M.succ (M.tv s i)
    else if k = M.num 3 then M.plus (M.tv s (M.left i)) (M.tv s (M.right i))
    else if k = M.num 4 then M.times (M.tv s (M.left i)) (M.tv s (M.right i))
    else M.zero := by
  change M.course evalOp s _ = _
  rw [M.course_eq,h.evalOp_eq]
  dsimp only
  rw [h.left_pair,h.right_pair]
  by_cases e : k = M.zero
  · simp only [ite_eq_left e]
  have lt := h.operand i e
  have l := h.pair_left_le (M.left i) (M.right i)
  have r := h.pair_right_le (M.left i) (M.right i)
  rw [h.pair_left_right] at l r
  rw [h.history_get _ _ lt,h.history_get _ _ (h.lt_of_le_of_lt l lt),
    h.history_get _ _ (h.lt_of_le_of_lt r lt)]
  rfl

theorem tv_var (s i : A) : M.tv s (M.pair M.zero i) = M.entry s i := by
  rw [h.tv_pair,ite_eq_left rfl]

theorem tv_zero (s : A) : M.tv s (M.pair M.one M.zero) = M.zero := by
  change M.tv s (M.pair (M.num 1) M.zero) = _
  simp [h.tv_pair,h.num_injective.eq_iff,show M.num 1 ≠ M.zero from h.one_ne_zero]

theorem tv_succ (s i : A) : M.tv s (M.pair (M.num 2) i) = M.succ (M.tv s i) := by
  rw [h.tv_pair,ite_eq_right (show M.num 2 ≠ M.zero from h.nonzero _),ite_eq_left rfl]

theorem tv_add (s i j : A) :
    M.tv s (M.pair (M.num 3) (M.pair i j)) = M.plus (M.tv s i) (M.tv s j) := by
  simp [h.tv_pair,h.left_pair,h.right_pair,h.num_injective.eq_iff,
    show M.num 3 ≠ M.zero from h.nonzero _]

theorem tv_mul (s i j : A) :
    M.tv s (M.pair (M.num 4) (M.pair i j)) = M.times (M.tv s i) (M.tv s j) := by
  simp [h.tv_pair,h.left_pair,h.right_pair,h.num_injective.eq_iff,
    show M.num 4 ≠ M.zero from h.nonzero _]

end Arithmetic
end Model
end Idempotent_Ultrafilters.Higher.PRCode
