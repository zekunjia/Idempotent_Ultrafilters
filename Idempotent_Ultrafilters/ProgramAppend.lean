module

public import Idempotent_Ultrafilters.ProgramArithmeticWord

/-! # Appending a bit by rebuilding a word one cell longer -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


def appendCell : PRCode 2 :=
  let p := left.at1 (.get 0 : PRCode 2)
  choose.at3 (sub.at2 (len.at1 p) (.get 1)) (right.at1 (.get 0)) (bit.at2 p (.get 1))

def appendDigit := (bits.build appendCell).at2 pair (succ.at1 (len.at1 (.get 0)))

namespace Model

variable {A : Type} (M : Model A)

def appendDigit := M.binary PRCode.appendDigit

theorem append_eq (p b : A) :
    M.appendDigit p b = M.build bits appendCell (M.pair p b) (M.succ (M.len p)) := by
  unfold appendDigit binary PRCode.appendDigit
  rw [M.run_at2,M.run_at1,M.run_at1,M.run_get,M.unary_succ]; rfl

namespace Arithmetic

variable {M} (h : M.Arithmetic) {b : A}
include h

theorem appendCell_eq (p b i : A) : M.binary appendCell (M.pair p b) i =
    M.branch (M.minus (M.len p) i) b (M.bit p i) := by
  unfold binary appendCell
  simp only [M.run_at1,M.run_at2,M.run_at3,M.run_get]
  change M.branch (M.minus (M.len (M.left (M.pair p b))) i)
    (M.right (M.pair p b)) (M.bit (M.left (M.pair p b)) i) = _
  rw [h.left_pair,h.right_pair]

theorem appendCell_le (p : A) (e : M.Le b M.one) (i : A) :
    M.Le (M.binary appendCell (M.pair p b) i) M.one := by
  rw [h.appendCell_eq]
  by_cases a : M.minus (M.len p) i = M.zero
  · rwa [a,M.branch_zero]
  rw [h.branch_ne a]
  exact h.bit_bound ..

theorem append_len (p : A) (e : M.Le b M.one) :
    M.len (M.appendDigit p b) = M.succ (M.len p) := by
  rw [M.append_eq]
  exact h.bit_lists.length_build h (fun j _ => h.appendCell_le p e j)

theorem append_old (p : A) (e : M.Le b M.one) {i : A} (a : M.Lt i (M.len p)) :
    M.bit (M.appendDigit p b) i = M.bit p i := by
  rw [M.append_eq]
  have d := (h.lt_succ_iff ..).mpr (h.le_of_lt a)
  exact (h.bit_lists.read_build h (fun j _ => h.appendCell_le p e j) d).trans
    ((h.appendCell_eq p b i).trans (h.branch_ne a _ _))

theorem append_last (p : A) (e : M.Le b M.one) :
    M.bit (M.appendDigit p b) (M.len p) = b := by
  rw [M.append_eq]
  have d := (h.lt_succ_iff ..).mpr (h.le_self (M.len p))
  refine (h.bit_lists.read_build h (fun j _ => h.appendCell_le p e j) d).trans ?_
  rw [h.appendCell_eq,h.minus_self,M.branch_zero]

end Arithmetic
end Model

end Idempotent_Ultrafilters.Higher.PRCode
