module

public import Idempotent_Ultrafilters.ProgramJoint
public import Idempotent_Ultrafilters.LambdaSplitAddress

/-! # Extracting a first edge and the remaining internal path -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda.Henkin

def pathOp : PRCode 3 :=
  let n : PRCode 3 := pred.at1 (.get 1)
  let p := left.at1 n
  let i := right.at1 n
  let part := entry.at2 (.get 2) p
  choose.at3 p (pair.at2 i .zero)
    (pair.at2 (left.at1 part) (child.at2 (right.at1 part) i))

def splitPath : PRCode 1 := (course pathOp).at2 .zero (.get 0)
def pathHead := left.at1 splitPath
def pathRest := right.at1 splitPath

namespace Model

variable {A : Type} (M : Model A)

def splitPath := M.unary PRCode.splitPath
def pathHead := M.unary PRCode.pathHead
def pathRest := M.unary PRCode.pathRest

theorem splitPath_eq (n : A) : M.splitPath n = M.course pathOp M.zero n := by
  unfold splitPath unary PRCode.splitPath
  rw [M.run_at2,M.run_zero,M.run_get]; rfl

theorem pathHead_eq (n : A) : M.pathHead n = M.left (M.splitPath n) := by
  unfold pathHead unary PRCode.pathHead
  rw [M.run_at1]; rfl

theorem pathRest_eq (n : A) : M.pathRest n = M.right (M.splitPath n) := by
  unfold pathRest unary PRCode.pathRest
  rw [M.run_at1]; rfl

theorem split_step (n : A) :
    let p := M.left (M.previous n)
    let i := M.right (M.previous n)
    let u := M.entry (M.table pathOp M.zero n) p
    M.splitPath n = M.branch p (M.pair i M.zero)
      (M.pair (M.left u) (M.child (M.right u) i)) := by
  rw [M.splitPath_eq,M.course_eq]
  unfold ternary pathOp
  simp only [M.run_at3,M.run_at2,M.run_at1,M.run_get,M.run_zero]
  rfl

namespace Arithmetic

variable {M} (h : M.Arithmetic)
include h

theorem path_split (p i : A) : M.splitPath (M.child p i) =
    M.branch p (M.pair i M.zero) (M.pair (M.pathHead p) (M.child (M.pathRest p) i)) := by
  have e : M.Lt p (M.child p i) := by
    rw [M.child_eq,h.lt_succ_iff]
    exact h.pair_left_le ..
  have t := h.history_get pathOp M.zero e
  rw [← M.splitPath_eq] at t
  have a : M.previous (M.child p i) = M.pair p i := by rw [M.child_eq,M.prev_succ]
  rw [M.split_step]
  rw [a,h.left_pair,h.right_pair,t,M.pathHead_eq,M.pathRest_eq]

theorem path_root (i : A) : M.pathHead (M.child M.zero i) = i ∧
    M.pathRest (M.child M.zero i) = M.zero := by
  rw [M.pathHead_eq,M.pathRest_eq,h.path_split,M.branch_zero,h.left_pair,h.right_pair]
  exact ⟨rfl,rfl⟩

theorem path_next {p : A} (e : p ≠ M.zero) (i : A) :
    M.pathHead (M.child p i) = M.pathHead p ∧
    M.pathRest (M.child p i) = M.child (M.pathRest p) i := by
  rw [M.pathHead_eq,M.pathRest_eq,h.path_split,h.branch_ne e,h.left_pair,h.right_pair]
  exact ⟨rfl,rfl⟩

end Arithmetic
end Model

open Lambda.Henkin.TreeCode

theorem std_splitPath (n : ℕ) : standard.splitPath n = Nat.pair (head n) (tail n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [standard.split_step]
      have e : standard.left (standard.previous 0) = standard.zero := by
        rw [std_left,std_previous,std_zero]; rfl
      rw [e,standard.branch_zero,std_pair,std_right,std_previous,std_zero]
      rfl
    | succ n =>
      have d : standard.child n.unpair.1 n.unpair.2 = n+1 := by
        rw [std_child,FixedTree.child,Nat.pair_unpair]
      rw [← d,standard_arithmetic.path_split,standard_arithmetic.branch_iff,
        standard.pathHead_eq,standard.pathRest_eq,ih n.unpair.1
          (Nat.lt_succ_of_le (Nat.unpair_left_le n)),std_left,std_right,Nat.unpair_pair,
        std_child,std_child,std_pair,std_pair,std_zero]
      unfold head tail
      rw [parts_child]
      split <;> rfl

theorem std_pathHead (n : ℕ) : standard.pathHead n = head n := by
  rw [standard.pathHead_eq,std_splitPath,std_left,Nat.unpair_pair]

theorem std_pathRest (n : ℕ) : standard.pathRest n = tail n := by
  rw [standard.pathRest_eq,std_splitPath,std_right,Nat.unpair_pair]

end Idempotent_Ultrafilters.Higher.PRCode
