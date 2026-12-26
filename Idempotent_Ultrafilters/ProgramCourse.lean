module

public import Idempotent_Ultrafilters.ProgramArithmeticHistory
public import Idempotent_Ultrafilters.ProgramCourseNumerals

/-!
# Course-of-values recursion as a numerical program

The step has three arguments: a fixed parameter, an index, and a table of
preceding values. Preservation of an arbitrary earlier entry needs only
quantifier-free induction with that entry's index as a parameter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

open scoped Classical

def ifEq {n : ℕ} (x y a b : PRCode n) :=
  choose.at3 (equal.at2 x y) a b

def table (op : PRCode 3) : PRCode 2 :=
  let z := pair.at2 (.get 0) (op.at3 (.get 2) (.get 0) (.get 1) : PRCode 3)
  byRight .zero ((history.build revised).at2 (pair.at2 (.get 1) z) (succ.at1 (.get 0)))

def course (op : PRCode 3) : PRCode 2 :=
  op.at3 (.get 0) (.get 1) (table op)

namespace Model

variable {A : Type} (M : Model A) (op : PRCode 3)

def table := M.binary (PRCode.table op)
def course := M.binary (PRCode.course op)

theorem table_zero (s : A) : M.table op s M.zero = M.zero :=
  (M.byRight_zero ..).trans (M.run_zero _)

theorem course_eq (s i : A) : M.course op s i =
    M.ternary op s i (M.table op s i) := by
  unfold course binary PRCode.course
  rw [M.run_at3,M.run_get,M.run_get]; rfl

theorem table_succ (s i : A) : M.table op s (M.succ i) = M.build history revised
    (M.pair (M.table op s i) (M.pair i (M.course op s i))) (M.succ i) := by
  rw [M.course_eq]
  unfold table PRCode.table
  dsimp only
  rw [M.byRight_succ,ternary]
  simp only [M.run_at2,M.run_at3,M.run_get,M.run_at1,M.unary_succ]
  rfl

namespace Arithmetic

variable {M} (h : M.Arithmetic)
include h

theorem branch_iff (i a b : A) : M.branch i a b = if i = M.zero then a else b := by
  split
  · next e => rw [e,M.branch_zero]
  · exact h.branch_ne ‹_› _ _

theorem run_ifEq {n : ℕ} (x y a b : PRCode n) (v : Fin n → A) :
    M.run (ifEq x y a b) v =
      if M.run x v = M.run y v then M.run a v else M.run b v := by
  rw [ifEq,M.run_at3,M.run_at2]
  change M.branch (M.equal _ _) _ _ = _
  rw [h.branch_iff,h.equal_iff]

theorem table_length (op : PRCode 3) (s n : A) : M.length history (M.table op s n) = n := by
  by_cases z : n = M.zero
  · rw [z,M.table_zero,h.history_lists.length_zero h]
  rw [← h.succ_previous z,M.table_succ]
  exact h.history_lists.length_build h (fun _ _ => trivial)

theorem history_get (op : PRCode 3) (s : A) {i n : A} (e : M.Lt i n) :
    M.entry (M.table op s n) i = M.course op s i := by
  have f : M.Computed (M.table op s) := Computed.binary (PRCode.table op) (.const _) .id
  refine h.induct (P := fun k => M.Lt i k → M.entry (M.table op s k) i = M.course op s i)
    (((Computed.const _).lt .id).imp ((f.binary PRCode.entry (.const _)).eq (.const _))) ?_ ?_ n e
  · exact fun d => (d (h.zero_le i)).elim
  intro k ih a
  rw [M.table_succ]
  change M.read history (M.build _ _ _ _) _ = _
  rw [h.history_lists.read_build h (fun _ _ => trivial) a,h.revised_eq,h.branch_iff,h.equal_iff]
  split
  · next u => rw [u]
  · next u => exact ih (h.lt_of_ne ((h.lt_succ_iff ..).mp a) (Ne.symm u))

theorem operand {k : A} (i : A) (r : k ≠ M.zero) : M.Lt i (M.pair k i) := by
  have a : M.Lt M.zero k := mt (h.le_zero_iff _).mp r
  by_cases e : M.Le i k
  · rw [h.pair_ge e]
    have u := h.lt_of_lt_of_le a (h.le_plus_right (M.times k k) k)
    have b := (h.plus_lt_plus_right _ _ i).mpr u
    rwa [h.zero_plus] at b
  rw [h.pair_lt e]
  apply h.lt_of_le_of_lt (h.self_square _)
  have b := (h.plus_lt_plus_left (M.times i i) ..).mpr a
  rwa [M.plus_zero] at b

end Arithmetic
end Model
end Idempotent_Ultrafilters.Higher.PRCode
