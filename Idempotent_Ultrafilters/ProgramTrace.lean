module

public import Idempotent_Ultrafilters.ProgramCourse

/-! # Programs for signed query traces

A trace is a list of pairs. Its numerical list representation stores the
paired entries directly, so both coordinates are read by the same lookup.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

def traceEntry : PRCode 1 := entry.at2 left right
def traceKey : PRCode 1 := left.at1 traceEntry
def markYes : PRCode 1 := ifEq (right.at1 traceEntry) (num 1) .zero (num 1)
def markRange : PRCode 1 := choose.at3 (sub.at2 (history.length.at1 left) right) (num 1) .zero

def traceOne (b : ℕ) : PRCode 1 := history.push.at2 (pair.at2 (.get 0) (num b)) .zero

def traceTwo (b d : ℕ) : PRCode 2 :=
  history.push.at2 (pair.at2 (.get 0) (num b)) ((traceOne d).at1 (.get 1))

namespace Model

variable {A : Type} (M : Model A)

open scoped Classical

def traceEntry := M.unary PRCode.traceEntry
def traceKey := M.unary PRCode.traceKey
def markYes := M.unary PRCode.markYes
def markRange := M.unary PRCode.markRange
def traceOne (b : ℕ) := M.unary (PRCode.traceOne b)
def traceTwo (b d : ℕ) := M.binary (PRCode.traceTwo b d)

theorem traceEntry_eq (z : A) : M.traceEntry z = M.entry (M.left z) (M.right z) := by
  unfold traceEntry unary PRCode.traceEntry
  rw [M.run_at2]
  rfl

theorem traceKey_eq (z : A) : M.traceKey z = M.left (M.traceEntry z) := by
  unfold traceKey unary PRCode.traceKey
  rw [M.run_at1]; rfl

theorem traceOne_eq (b : ℕ) (x : A) :
    M.traceOne b x = M.push history (M.pair x (M.num b)) M.zero := by
  unfold traceOne unary PRCode.traceOne
  rw [M.run_at2,M.run_at2,M.run_get,M.run_num,M.run_zero]
  rfl

theorem traceTwo_eq (b d : ℕ) (x y : A) :
    M.traceTwo b d x y = M.push history (M.pair x (M.num b)) (M.traceOne d y) := by
  unfold traceTwo binary PRCode.traceTwo
  rw [M.run_at2,M.run_at2,M.run_get,M.run_num,M.run_at1,M.run_get]
  rfl

namespace Arithmetic

variable {M} (h : M.Arithmetic)
include h

theorem markYes_eq (z : A) :
    M.markYes z = if M.right (M.traceEntry z) = M.one then M.zero else M.one := by
  unfold markYes unary PRCode.markYes
  rw [h.run_ifEq,M.run_at1,M.run_num,M.run_zero]
  rfl

theorem markRange_eq (z : A) :
    M.markRange z = if M.Lt (M.right z) (M.length history (M.left z))
      then M.zero else M.one := by
  unfold markRange unary PRCode.markRange
  rw [M.run_at3,M.run_at2,M.run_at1,M.run_num,M.run_zero]
  change M.branch (M.minus (M.length history (M.left z)) (M.right z)) M.one M.zero = _
  rw [h.branch_iff,Lt,Le]
  split_ifs <;> rfl

theorem markRange_pair (t i : A) :
    M.markRange (M.pair t i) = M.zero ↔ M.Lt i (M.length history t) := by
  rw [h.markRange_eq,h.left_pair,h.right_pair]
  simp [h.one_ne_zero]

theorem markYes_iff (z : A) : M.markYes z = M.zero ↔ M.right (M.traceEntry z) = M.one := by
  rw [h.markYes_eq]
  simp [h.one_ne_zero]

theorem traceSlot {t i x b : A} (e : M.entry t i = M.pair x b) :
    M.traceKey (M.pair t i) = x ∧ (M.markYes (M.pair t i) = M.zero ↔ b = M.one) := by
  rw [M.traceKey_eq,h.markYes_iff,M.traceEntry_eq,h.left_pair,h.right_pair,e,
    h.left_pair,h.right_pair]
  exact ⟨rfl,Iff.rfl⟩

theorem traceHead (x t : A) : M.entry (M.push history x t) M.zero = x := by
  change M.read history _ _ = _
  rw [M.read_eq,M.skip_zero,h.history_lists.head_push trivial]

end Arithmetic
end Model
end Idempotent_Ultrafilters.Higher.PRCode
