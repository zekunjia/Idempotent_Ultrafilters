module

public import Idempotent_Ultrafilters.ProgramArithmeticBits
public import Idempotent_Ultrafilters.ProgramArithmeticHistory

/-! # Prefix testing with a witness at the first mismatching bit -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

def mismatch : PRCode 2 := bar.at1 (equal.at2 (bit.at2 (left.at1 (.get 0)) (.get 1))
  (bit.at2 (right.at1 (.get 0)) (.get 1)))

def diff : PRCode 2 := (find mismatch).at2 pair (len.at1 (.get 0))

def extendsB : PRCode 2 :=
  let k := len.at1 (.get 0 : PRCode 2)
  sign.at1 (add.at2 (sub.at2 k (len.at1 (.get 1))) (equal.at2 diff k))

namespace Model

variable {A : Type} (M : Model A)

def diff := M.binary PRCode.diff
def extendsB := M.binary PRCode.extendsB

theorem diff_eq (x y : A) : M.diff x y = M.find mismatch (M.pair x y) (M.len x) := by
  unfold diff binary PRCode.diff
  rw [M.run_at2,M.run_at1,M.run_get]; rfl

theorem extendsB_eq (x y : A) : M.extendsB x y =
    M.sign (M.plus (M.minus (M.len x) (M.len y)) (M.equal (M.diff x y) (M.len x))) := by
  unfold extendsB binary PRCode.extendsB
  simp only [M.run_at1,M.run_at2,M.run_get]; rfl

namespace Arithmetic

variable {M} (h : M.Arithmetic) {x y i : A}
include h

theorem mismatch_iff (x y i : A) :
    M.binary mismatch (M.pair x y) i = M.zero ↔ M.bit x i ≠ M.bit y i := by
  unfold binary mismatch
  simp only [M.run_at1,M.run_at2,M.run_get]
  change M.bar (M.equal (M.bit (M.left (M.pair x y)) i)
    (M.bit (M.right (M.pair x y)) i)) = M.zero ↔ _
  rw [h.left_pair,h.right_pair,h.bar_iff,ne_eq,h.equal_iff]

theorem diff_bound (x y : A) : M.Le (M.diff x y) (M.len x) := by
  rw [M.diff_eq]; exact (h.find_bounds ..).1

theorem diff_cases (x y : A) : M.diff x y = M.len x ∨
    M.Lt (M.diff x y) (M.len x) ∧ M.bit x (M.diff x y) ≠ M.bit y (M.diff x y) := by
  by_cases e : M.diff x y = M.len x
  · exact .inl e
  refine .inr ⟨h.lt_of_ne (h.diff_bound ..) e,(h.mismatch_iff ..).mp ?_⟩
  rw [M.diff_eq] at e ⊢
  exact (h.find_bounds ..).2.resolve_left e

theorem before_diff (e : M.Lt i (M.diff x y)) : M.bit x i = M.bit y i := by
  rw [M.diff_eq] at e
  exact Classical.byContradiction fun a => h.find_miss e ((h.mismatch_iff ..).mpr a)

theorem diff_iff (x y : A) : M.diff x y = M.len x ↔
    ∀ i, M.Lt i (M.len x) → M.bit x i = M.bit y i := by
  refine ⟨fun e _ d => h.before_diff (by rwa [e]),fun d => ?_⟩
  exact (h.diff_cases ..).resolve_right fun a => a.2 (d _ a.1)

theorem prefix_iff (x y : A) : M.extendsB x y = M.zero ↔
    M.Le (M.len x) (M.len y) ∧ M.diff x y = M.len x := by
  rw [M.extendsB_eq,h.sign_iff,h.plus_zero_iff,h.equal_iff]; rfl

theorem prefix_len (a : M.extendsB x y = M.zero) : M.Le (M.len x) (M.len y) :=
  ((h.prefix_iff ..).mp a).1

theorem prefix_bit (a : M.extendsB x y = M.zero) (b : M.Lt i (M.len x)) :
    M.bit x i = M.bit y i := (h.diff_iff ..).mp ((h.prefix_iff ..).mp a).2 i b

theorem prefix_witness (a : M.Le (M.len x) (M.len y)) (b : M.extendsB x y ≠ M.zero) :
    M.Lt (M.diff x y) (M.len x) ∧ M.bit x (M.diff x y) ≠ M.bit y (M.diff x y) :=
  (h.diff_cases ..).resolve_left (fun e => b ((h.prefix_iff ..).mpr ⟨a,e⟩))

end Arithmetic
end Model
end Idempotent_Ultrafilters.Higher.PRCode
