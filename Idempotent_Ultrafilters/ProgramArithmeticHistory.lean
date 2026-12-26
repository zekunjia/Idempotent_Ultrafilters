module

public import Idempotent_Ultrafilters.ProgramArithmeticBuild

/-! # Numerical lists and updates of finite assignments -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

def history : Cells where
  push := succ.at1 pair
  head := left.at1 pred
  tail := right.at1 pred

def tri : PRCode 1 := .prec .zero (add.at2 (.get 1) (.get 0))
def equal : PRCode 2 := add.at2 sub (sub.at2 (.get 1) (.get 0))
def entry := history.read

def revised : PRCode 2 :=
  let i := left.at1 (right.at1 (.get 0 : PRCode 2))
  let x := right.at1 (right.at1 (.get 0 : PRCode 2))
  choose.at3 (equal.at2 i (.get 1)) x (entry.at2 (left.at1 (.get 0)) (.get 1))

def put : PRCode 2 :=
  let i := left.at1 (.get 1 : PRCode 2)
  let k := succ.at1 (add.at2 i (tri.at1 (history.length.at1 (.get 0))))
  (history.build revised).at2 pair k

namespace Model

variable {A : Type} (M : Model A)

def tri := M.unary PRCode.tri
def equal := M.binary PRCode.equal
def entry := M.binary PRCode.entry
def put := M.binary PRCode.put

theorem hist_push (x y : A) : M.push history x y = M.succ (M.pair x y) := by
  unfold push history binary
  rw [M.run_at1,M.unary_succ]; rfl

theorem hist_head (x : A) : M.head history x = M.left (M.previous x) := by
  unfold head history unary
  rw [M.run_at1]; rfl

theorem hist_tail (x : A) : M.tail history x = M.right (M.previous x) := by
  unfold tail history unary
  rw [M.run_at1]; rfl

theorem tri_zero : M.tri M.zero = M.zero :=
  (M.run_prec_zero .zero (add.at2 (.get 1) (.get 0)) Fin.elim0).trans (M.run_zero _)

theorem tri_succ (i : A) : M.tri (M.succ i) = M.plus (M.tri i) i := by
  refine (M.run_prec_succ .zero (add.at2 (.get 1) (.get 0)) i Fin.elim0).trans ?_
  rw [M.run_at2,M.run_get,M.run_get]; rfl

theorem equal_eq (i j : A) : M.equal i j = M.plus (M.minus i j) (M.minus j i) := by
  unfold equal binary PRCode.equal
  rw [M.run_at2,M.run_at2,M.run_get,M.run_get]; rfl

namespace Arithmetic

variable {M} (h : M.Arithmetic)
include h

theorem equal_iff (x y : A) : M.equal x y = M.zero ↔ x = y := by
  rw [M.equal_eq,h.plus_zero_iff]
  exact ⟨fun e => h.antisymm e.1 e.2, by rintro rfl; exact ⟨h.minus_self _,h.minus_self _⟩⟩

theorem self_square (x : A) : M.Le x (M.times x x) := by
  by_cases a : x = M.zero
  · rw [a]; exact h.zero_le _
  have b := h.times_mono ((h.one_le x).mpr a) x
  rwa [one,M.times_succ,M.times_zero,h.zero_plus] at b

theorem pair_right_le (x y : A) : M.Le y (M.pair x y) := by
  by_cases a : M.Le y x
  · rw [h.pair_ge a]; exact h.le_plus_right ..
  rw [h.pair_lt a]
  exact h.trans (h.self_square y) (h.le_plus ..)

theorem pair_left_le (x y : A) : M.Le x (M.pair x y) := by
  by_cases a : M.Le y x
  · rw [h.pair_ge a]; exact h.trans (h.le_plus_right ..) (h.le_plus ..)
  rw [h.pair_lt a]; exact h.le_plus_right ..

theorem pair_zero : M.pair M.zero M.zero = M.zero := by
  rw [h.pair_ge (h.le_self _),M.times_zero,M.plus_zero,M.plus_zero]

theorem history_lists : M.Lists history (fun _ => True) where
  head_zero := by
    rw [M.hist_head,M.prev_zero]
    have a := h.left_pair M.zero M.zero
    rwa [h.pair_zero] at a
  tail_zero := by
    rw [M.hist_tail,M.prev_zero]
    have a := h.right_pair M.zero M.zero
    rwa [h.pair_zero] at a
  output _ := trivial
  head_push _ _ := by rw [M.hist_head,M.hist_push,M.prev_succ,h.left_pair]
  tail_push _ _ := by rw [M.hist_tail,M.hist_push,M.prev_succ,h.right_pair]
  nonempty _ _ := by rw [M.hist_push]; exact h.nonzero _
  peel e := by rw [M.hist_head,M.hist_tail,M.hist_push,h.pair_left_right,h.succ_previous e]
  descends {x} e := by
    rw [M.hist_tail]
    have a := h.pair_right_le (M.left (M.previous x)) (M.right (M.previous x))
    rw [h.pair_left_right] at a
    exact h.lt_of_le_of_lt a (by rw [← h.succ_le,h.succ_previous e]; exact h.le_self _)

theorem revised_eq (x i y j : A) :
    M.binary revised (M.pair x (M.pair i y)) j = M.branch (M.equal i j) y (M.entry x j) := by
  unfold binary revised
  simp only [M.run_at3,M.run_at2,M.run_at1,M.run_get]
  let a := M.pair x (M.pair i y)
  change M.branch (M.equal (M.left (M.right a)) j) (M.right (M.right a))
    (M.entry (M.left a) j) = _
  rw [show M.right a = M.pair i y from h.right_pair .., h.left_pair,h.right_pair,
    show M.left a = x from h.left_pair ..]

theorem put_eq (x i y : A) : M.put x (M.pair i y) = M.build history revised
    (M.pair x (M.pair i y)) (M.succ (M.plus i (M.tri (M.length history x)))) := by
  unfold put binary PRCode.put
  simp only [M.run_at2,M.run_at1,M.run_get,M.unary_succ]
  change M.build history revised (M.pair x (M.pair i y))
    (M.succ (M.plus (M.left (M.pair i y)) (M.tri (M.length history x)))) = _
  rw [h.left_pair]

theorem tri_bound (x : A) : M.Le x (M.succ (M.tri x)) := by
  by_cases e : x = M.zero
  · rw [e]; exact h.zero_le _
  rw [← h.succ_previous e,M.tri_succ,h.succ_le_succ]
  exact h.le_plus_right ..

theorem entry_put (x i y j : A) :
    M.entry (M.put x (M.pair i y)) j = M.branch (M.equal i j) y (M.entry x j) := by
  rw [h.put_eq]
  let k := M.succ (M.plus i (M.tri (M.length history x)))
  let u := M.pair x (M.pair i y)
  have hl := h.history_lists
  change M.read history (M.build history revised u k) j = _
  by_cases e : M.Lt j k
  · rw [hl.read_build h (fun _ _ => trivial) e]
    exact h.revised_eq ..
  have a : M.Le k j := Classical.byContradiction fun b => e b
  have d : M.Le (M.length history x) k :=
    h.trans (h.tri_bound _) ((h.succ_le_succ ..).mpr (h.le_plus_right ..))
  have b : M.Lt i j := h.lt_of_lt_of_le ((h.lt_succ_iff ..).mpr (h.le_plus ..)) a
  have r : M.equal i j ≠ M.zero := fun v => b (by rw [(h.equal_iff ..).mp v]; exact h.le_self _)
  rw [hl.outside h (by rw [hl.length_build h (fun _ _ => trivial)]; exact a),h.branch_ne r]
  exact (hl.outside h (h.trans d a)).symm

theorem hist_eq (x i y : A) : M.entry (M.put x (M.pair i y)) i = y := by
  rw [h.entry_put,(h.equal_iff ..).mpr rfl,M.branch_zero]

theorem hist_ne (x i y : A) {j : A} (e : j ≠ i) :
    M.entry (M.put x (M.pair i y)) j = M.entry x j := by
  rw [h.entry_put,h.branch_ne (fun v => e ((h.equal_iff ..).mp v).symm)]

end Arithmetic
end Model
end Idempotent_Ultrafilters.Higher.PRCode
