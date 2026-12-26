module

public import Idempotent_Ultrafilters.ProgramSyntaxTests
public import Idempotent_Ultrafilters.LambdaEnrichedDepth

/-! # Measuring tree addresses by the length of their reversed path -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda Lambda.Henkin

def child := history.push

def path : Cells where
  push := child.at2 (.get 1) (.get 0)
  head := history.tail
  tail := history.head

def depth := path.length

namespace Model

variable {A : Type} (M : Model A)

def child := M.binary PRCode.child
def depth := M.unary PRCode.depth

theorem path_push (x i : A) : M.push path i x = M.child x i := by
  unfold push binary path
  rw [M.run_at2,M.run_get,M.run_get]
  rfl

theorem child_eq (x i : A) : M.child x i = M.succ (M.pair x i) := M.hist_push x i

namespace Arithmetic

variable {M} (h : M.Arithmetic)

include h

theorem path_lists : M.Lists path (fun _ => True) where
  head_zero := h.history_lists.tail_zero
  tail_zero := h.history_lists.head_zero
  output _ := trivial
  head_push _ _ := by rw [M.path_push]; exact h.history_lists.tail_push trivial _
  tail_push _ _ := by rw [M.path_push]; exact h.history_lists.head_push trivial _
  nonempty _ _ := by rw [M.path_push,M.child_eq]; exact h.nonzero _
  peel e := by rw [M.path_push]; exact h.history_lists.peel e
  descends {x} e := by
    change M.Lt (M.head history x) x
    rw [M.hist_head]
    have a := h.pair_left_le (M.left (M.previous x)) (M.right (M.previous x))
    rw [h.pair_left_right] at a
    exact h.lt_of_le_of_lt a (by rw [← h.succ_le,h.succ_previous e]; exact h.le_self _)

theorem depth_zero : M.depth M.zero = M.zero := h.path_lists.length_zero h

theorem depth_child (x i : A) : M.depth (M.child x i) = M.succ (M.depth x) := by
  rw [← M.path_push]
  exact h.path_lists.length_push h trivial x

end Arithmetic
end Model

theorem std_child (x i : ℕ) : standard.child x i = FixedTree.child x i := by
  rw [standard.child_eq,std_pair]; rfl

theorem std_depth (n : ℕ) : standard.depth n = Frame.VarTree.depth n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [Frame.VarTree.depth]; exact standard_arithmetic.depth_zero
    | succ n =>
      have e : standard.child n.unpair.1 n.unpair.2 = n+1 := by
        rw [std_child,FixedTree.child,Nat.pair_unpair]
      rw [← e,standard_arithmetic.depth_child,std_child,Frame.VarTree.depth_child,
        ih n.unpair.1 (Nat.lt_succ_of_le (Nat.unpair_left_le n))]
      rfl

end Idempotent_Ultrafilters.Higher.PRCode
