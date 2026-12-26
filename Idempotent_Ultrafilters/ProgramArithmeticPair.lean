module

public import Idempotent_Ultrafilters.ProgramArithmeticRoot

/-! # Pairing by concentric square boundaries and its two projections -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

def pair : PRCode 2 :=
  let i : PRCode 2 := .get 0
  let j : PRCode 2 := .get 1
  choose.at3 (sub.at2 j i) (add.at2 (add.at2 (mul.at2 i i) i) j)
    (add.at2 (mul.at2 j j) i)

def offset : PRCode 1 := sub.at2 (.get 0) (mul.at2 root root)
def left : PRCode 1 := choose.at3 (sub.at2 root offset) root offset
def right : PRCode 1 := choose.at3 (sub.at2 root offset) (sub.at2 offset root) root

namespace Model

variable {A : Type} (M : Model A)

def pair := M.binary PRCode.pair
def offset := M.unary PRCode.offset
def left := M.unary PRCode.left
def right := M.unary PRCode.right

theorem pair_eq (i j : A) : M.pair i j = M.branch (M.minus j i)
    (M.plus (M.plus (M.times i i) i) j) (M.plus (M.times j j) i) := by
  unfold pair binary PRCode.pair
  simp only [M.run_at3,M.run_at2,M.run_get]
  rfl

theorem offset_eq (x : A) :
    M.offset x = M.minus x (M.times (M.root x) (M.root x)) := by
  unfold offset unary PRCode.offset
  rw [M.run_at2,M.run_at2,M.run_get]; rfl

theorem left_eq (x : A) : M.left x = M.branch (M.minus (M.root x) (M.offset x))
    (M.root x) (M.offset x) := by
  unfold left unary PRCode.left
  rw [M.run_at3,M.run_at2]; rfl

theorem right_eq (x : A) : M.right x = M.branch (M.minus (M.root x) (M.offset x))
    (M.minus (M.offset x) (M.root x)) (M.root x) := by
  unfold right unary PRCode.right
  rw [M.run_at3,M.run_at2,M.run_at2]; rfl

namespace Arithmetic

variable {M} (h : M.Arithmetic) {i j : A}
include h

theorem pair_lt (e : M.Lt i j) : M.pair i j = M.plus (M.times j j) i := by
  rw [M.pair_eq,h.branch_ne e]

theorem pair_ge (e : M.Le j i) :
    M.pair i j = M.plus (M.plus (M.times i i) i) j := by
  obtain ⟨a,rfl⟩ := (h.le_iff ..).mp e
  rw [M.pair_eq,h.minus_plus,h.minus_self,h.zero_minus,M.branch_zero]

private theorem square_add (e : M.Le i (M.plus j j)) :
    M.root (M.plus (M.times j j) i) = j ∧ M.offset (M.plus (M.times j j) i) = i := by
  have a : M.root (M.plus (M.times j j) i) = j := by
    apply h.root_unique (h.le_plus ..)
    rw [h.square_succ,h.lt_succ_iff,h.plus_le_plus_left]; exact e
  exact ⟨a,by rw [M.offset_eq,a,h.plus_minus_left]⟩

theorem unpair (i j : A) : M.left (M.pair i j) = i ∧ M.right (M.pair i j) = j := by
  rw [M.left_eq,M.right_eq]
  by_cases e : M.Le j i
  · obtain ⟨a,b⟩ := h.square_add ((h.plus_le_plus_left i j i).mpr e)
    rw [h.pair_ge e,h.plus_assoc,a,b,show M.minus i (M.plus i j) = M.zero from h.le_plus ..,
      M.branch_zero,M.branch_zero,h.plus_minus_left]
    exact ⟨rfl,rfl⟩
  obtain ⟨a,b⟩ := h.square_add (h.trans ((h.total i j).resolve_right e) (h.le_plus j j))
  rw [h.pair_lt e,a,b,h.branch_ne e,h.branch_ne e]
  exact ⟨rfl,rfl⟩

theorem left_pair (i j : A) : M.left (M.pair i j) = i := (h.unpair i j).1
theorem right_pair (i j : A) : M.right (M.pair i j) = j := (h.unpair i j).2

theorem pair_left_right (x : A) : M.pair (M.left x) (M.right x) = x := by
  obtain ⟨a,b⟩ := h.root_bounds x
  have c : M.plus (M.times (M.root x) (M.root x)) (M.offset x) = x := by
    rw [M.offset_eq,h.restore a]
  rw [M.left_eq,M.right_eq]
  by_cases e : M.Le (M.root x) (M.offset x)
  · rw [show M.minus _ _ = M.zero from e,M.branch_zero,M.branch_zero]
    have d : M.Le (M.minus (M.offset x) (M.root x)) (M.root x) := by
      apply (h.plus_le_plus_left (M.root x) ..).mp
      rw [h.restore e]
      apply (h.plus_le_plus_left (M.times (M.root x) (M.root x)) ..).mp
      rw [c]
      rwa [h.square_succ,h.lt_succ_iff] at b
    rw [h.pair_ge d,h.plus_assoc,h.restore e,c]
  rw [h.branch_ne e,h.branch_ne e,h.pair_lt e,c]

end Arithmetic
end Model
end Idempotent_Ultrafilters.Higher.PRCode
