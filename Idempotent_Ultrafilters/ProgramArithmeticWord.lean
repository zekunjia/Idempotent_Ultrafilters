module

public import Idempotent_Ultrafilters.ProgramArithmeticPrefix

/-! # Operations on finite binary words in a numerical program model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

/-- Complement each bit at or after the cutoff. -/
def flipped : PRCode 2 :=
  let i : PRCode 2 := .get 1
  let b := bit.at2 (right.at1 (.get 0)) i
  choose.at3 (sub.at2 (left.at1 (.get 0)) i) (bar.at1 b) b

def flip : PRCode 2 := (bits.build flipped).at2 pair (len.at1 (.get 1))

def extend : PRCode 2 :=
  (bits.build bit).at2 (.get 0) (add.at2 (len.at1 (.get 0)) (succ.at1 (.get 1)))

namespace Model

variable {A : Type} (M : Model A)

def flip := M.binary PRCode.flip
def extend := M.binary PRCode.extend

theorem flip_eq (k x : A) : M.flip k x = M.build bits flipped (M.pair k x) (M.len x) := by
  unfold flip binary PRCode.flip
  rw [M.run_at2,M.run_at1,M.run_get]; rfl

theorem extend_eq (x y : A) : M.extend x y =
    M.build bits PRCode.bit x (M.plus (M.len x) (M.succ y)) := by
  unfold extend binary PRCode.extend
  rw [M.run_at2,M.run_at2,M.run_at1,M.run_at1,M.run_get,M.run_get,M.unary_succ]; rfl

namespace Arithmetic

variable {M} (h : M.Arithmetic) {x k i : A}
include h

theorem flipped_eq (k x i : A) : M.binary flipped (M.pair k x) i =
    M.branch (M.minus k i) (M.bar (M.bit x i)) (M.bit x i) := by
  unfold binary flipped
  simp only [M.run_at1,M.run_at2,M.run_at3,M.run_get]
  let b := M.bit (M.right (M.pair k x)) i
  change M.branch (M.minus (M.left (M.pair k x)) i) (M.bar b) b = _
  unfold b
  rw [h.left_pair,h.right_pair]

theorem flipped_bound (k x i : A) : M.Le (M.binary flipped (M.pair k x) i) M.one := by
  rw [h.flipped_eq]
  by_cases e : M.Le k i
  · rw [show M.minus k i = M.zero from e,M.branch_zero]; exact h.bar_bound _
  rw [h.branch_ne e]; exact h.bit_bound ..

theorem flip_len (k x : A) : M.len (M.flip k x) = M.len x := by
  rw [M.flip_eq]
  exact h.bit_lists.length_build h (fun j _ => h.flipped_bound k x j)

theorem flip_bit (k : A) (a : M.Lt i (M.len x)) :
    M.bit (M.flip k x) i = M.branch (M.minus k i) (M.bar (M.bit x i)) (M.bit x i) := by
  rw [M.flip_eq,← h.flipped_eq]
  exact h.bit_lists.read_build h (fun j _ => h.flipped_bound k x j) a

theorem flip_before (a : M.Lt i (M.len x)) (b : M.Lt i k) :
    M.bit (M.flip k x) i = M.bit x i := by
  rw [h.flip_bit k a,h.branch_ne b]

theorem flip_after (a : M.Lt i (M.len x)) (b : ¬ M.Lt i k) :
    M.bit (M.flip k x) i = M.bar (M.bit x i) := by
  have e : M.minus k i = M.zero := Classical.byContradiction b
  rw [h.flip_bit k a,e,M.branch_zero]

theorem flip_twice (k x : A) : M.flip k (M.flip k x) = x := by
  have a : M.len (M.flip k (M.flip k x)) = M.len x := by rw [h.flip_len,h.flip_len]
  apply h.bit_lists.ext h a
  intro i d
  change M.Lt i (M.len (M.flip k (M.flip k x))) at d
  rw [a] at d
  have b : M.Lt i (M.len (M.flip k x)) := by rwa [h.flip_len]
  change M.bit (M.flip k (M.flip k x)) i = M.bit x i
  by_cases e : M.Lt i k
  · rw [h.flip_before b e,h.flip_before d e]
  rw [h.flip_after b e,h.flip_after d e,h.bar_twice (h.bit_bound ..)]

theorem extend_len (x y : A) : M.len (M.extend x y) = M.plus (M.len x) (M.succ y) := by
  rw [M.extend_eq]
  exact h.bit_lists.length_build h (fun j _ => h.bit_bound x j)

theorem extend_bit (x y : A) (a : M.Lt i (M.len (M.extend x y))) :
    M.bit (M.extend x y) i = M.bit x i := by
  rw [M.extend_eq]
  rw [h.extend_len] at a
  exact h.bit_lists.read_build h (fun j _ => h.bit_bound x j) a

theorem extend_spec (x y : A) :
    M.extendsB x (M.extend x y) = M.zero ∧ M.Lt y (M.len (M.extend x y)) := by
  have a : M.Le (M.len x) (M.len (M.extend x y)) := by rw [h.extend_len]; exact h.le_plus ..
  rw [h.prefix_iff,h.diff_iff]
  refine ⟨⟨a,fun i e => (h.extend_bit x y (h.lt_of_lt_of_le e a)).symm⟩,?_⟩
  rw [h.extend_len,M.plus_succ,h.lt_succ_iff]
  exact h.le_plus_right ..

end Arithmetic
end Model
end Idempotent_Ultrafilters.Higher.PRCode
