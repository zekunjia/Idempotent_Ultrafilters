module

public import Idempotent_Ultrafilters.ProgramDomainInduction
public import Idempotent_Ultrafilters.ProgramCourse

/-! # Computing multiplicities of free variables in term and formula codes

The parameter of a course-of-values program is a variable index. Multiplicities
rather than flags retain the exact length of the canonical finite assignment.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

open scoped Classical

def termOp : PRCode 3 :=
  let k : PRCode 3 := left.at1 (.get 1)
  let t : PRCode 3 := right.at1 (.get 1)
  let both := add.at2 (entry.at2 (.get 2) (left.at1 t)) (entry.at2 (.get 2) (right.at1 t))
  ifEq k .zero (ifEq (.get 0) t (num 1) .zero)
    (ifEq k (num 2) (entry.at2 (.get 2) t)
      (ifEq k (num 3) both (ifEq k (num 4) both .zero)))

def termCount := course termOp

def freeOp : PRCode 3 :=
  let k : PRCode 3 := left.at1 (.get 1)
  let t : PRCode 3 := right.at1 (.get 1)
  let x := left.at1 t
  let y := right.at1 t
  let atom := add.at2 (termCount.at2 (.get 0) x) (termCount.at2 (.get 0) y)
  let both := add.at2 (entry.at2 (.get 2) x) (entry.at2 (.get 2) y)
  ifEq k .zero atom (ifEq k (num 1) atom
    (ifEq k (num 3) (entry.at2 (.get 2) t)
      (ifEq k (num 4) both
        (ifEq k (num 5) (ifEq (.get 0) x .zero (entry.at2 (.get 2) y))
          (termCount.at2 (.get 0) t)))))

def freeCount := course freeOp

namespace Model

variable {A : Type} (M : Model A)

def termCount := M.binary PRCode.termCount
def freeCount := M.binary PRCode.freeCount

namespace Arithmetic

variable {M} (h : M.Arithmetic)
include h

theorem parts_le (t : A) : M.Le (M.left t) t ∧ M.Le (M.right t) t := by
  have l := h.pair_left_le (M.left t) (M.right t)
  have r := h.pair_right_le (M.left t) (M.right t)
  rw [h.pair_left_right] at l r
  exact ⟨l,r⟩

theorem termOp_eq (i p a : A) : M.ternary termOp i p a =
    let k := M.left p
    let t := M.right p
    let both := M.plus (M.entry a (M.left t)) (M.entry a (M.right t))
    if k = M.zero then (if i = t then M.one else M.zero)
    else if k = M.num 2 then M.entry a t
    else if k = M.num 3 then both else if k = M.num 4 then both else M.zero := by
  unfold ternary termOp
  simp only [h.run_ifEq,M.run_at1,M.run_at2,M.run_get,M.run_num,M.run_zero]
  rfl

theorem termCount_pair (i k t : A) : M.termCount i (M.pair k t) =
    let both := M.plus (M.termCount i (M.left t)) (M.termCount i (M.right t))
    if k = M.zero then (if i = t then M.one else M.zero)
    else if k = M.num 2 then M.termCount i t
    else if k = M.num 3 then both else if k = M.num 4 then both else M.zero := by
  change M.course termOp i _ = _
  rw [M.course_eq,h.termOp_eq]
  dsimp only
  rw [h.left_pair,h.right_pair]
  by_cases e : k = M.zero
  · simp only [ite_eq_left e]
  have lt := h.operand t e
  obtain ⟨l,r⟩ := h.parts_le t
  rw [h.history_get _ _ lt,h.history_get _ _ (h.lt_of_le_of_lt l lt),
    h.history_get _ _ (h.lt_of_le_of_lt r lt)]
  rfl

theorem freeOp_eq (i p a : A) : M.ternary freeOp i p a =
    let k := M.left p
    let t := M.right p
    let x := M.left t
    let y := M.right t
    let atom := M.plus (M.termCount i x) (M.termCount i y)
    if k = M.zero then atom else if k = M.num 1 then atom
    else if k = M.num 3 then M.entry a t
    else if k = M.num 4 then M.plus (M.entry a x) (M.entry a y)
    else if k = M.num 5 then (if i = x then M.zero else M.entry a y)
    else M.termCount i t := by
  unfold ternary freeOp
  simp only [h.run_ifEq,M.run_at1,M.run_at2,M.run_get,M.run_num,M.run_zero]
  rfl

theorem freeCount_pair (i k t : A) : M.freeCount i (M.pair k t) =
    let x := M.left t
    let y := M.right t
    let atom := M.plus (M.termCount i x) (M.termCount i y)
    if k = M.zero then atom else if k = M.num 1 then atom
    else if k = M.num 3 then M.freeCount i t
    else if k = M.num 4 then M.plus (M.freeCount i x) (M.freeCount i y)
    else if k = M.num 5 then (if i = x then M.zero else M.freeCount i y)
    else M.termCount i t := by
  change M.course freeOp i _ = _
  rw [M.course_eq,h.freeOp_eq]
  dsimp only
  rw [h.left_pair,h.right_pair]
  by_cases e : k = M.zero
  · simp only [ite_eq_left e]
  have lt := h.operand t e
  obtain ⟨l,r⟩ := h.parts_le t
  rw [h.history_get _ _ lt,h.history_get _ _ (h.lt_of_le_of_lt l lt),
    h.history_get _ _ (h.lt_of_le_of_lt r lt)]
  rfl

end Arithmetic
end Model
end Idempotent_Ultrafilters.Higher.PRCode
