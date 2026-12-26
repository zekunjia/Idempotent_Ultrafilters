module

public import Idempotent_Ultrafilters.ProgramArithmeticPair

/-! # Bounded numerical tests and choice from the two components of a pair -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

def min : PRCode 2 := choose.at3 (sub.at2 (.get 0) (.get 1)) (.get 0) (.get 1)
def max : PRCode 2 := choose.at3 (sub.at2 (.get 0) (.get 1)) (.get 1) (.get 0)
def bar : PRCode 1 := sub.at2 one (.get 0)
def sign : PRCode 1 := min.at2 (.get 0) one
def pick : PRCode 2 := choose.at3 (.get 1) (left.at1 (.get 0)) (right.at1 (.get 0))

namespace Model

variable {A : Type} (M : Model A)

def minimum := M.binary PRCode.min
def maximum := M.binary PRCode.max
def bar := M.unary PRCode.bar
def sign := M.unary PRCode.sign
def pick := M.binary PRCode.pick

theorem min_eq (x y : A) : M.minimum x y = M.branch (M.minus x y) x y := by
  unfold minimum binary PRCode.min
  rw [M.run_at3,M.run_at2,M.run_get,M.run_get]; rfl

theorem max_eq (x y : A) : M.maximum x y = M.branch (M.minus x y) y x := by
  unfold maximum binary PRCode.max
  rw [M.run_at3,M.run_at2,M.run_get,M.run_get]; rfl

theorem bar_eq (x : A) : M.bar x = M.minus M.one x := by
  unfold bar unary PRCode.bar
  rw [M.run_at2,M.run_get,M.run_one]; rfl

theorem sign_eq (x : A) : M.sign x = M.minimum x M.one := by
  unfold sign unary PRCode.sign
  rw [M.run_at2,M.run_get,M.run_one]; rfl

theorem pick_eq (x y : A) : M.pick x y = M.branch y (M.left x) (M.right x) := by
  unfold pick binary PRCode.pick
  rw [M.run_at3,M.run_at1,M.run_at1,M.run_get,M.run_get]; rfl

@[simp] theorem bar_zero : M.bar M.zero = M.one := by rw [M.bar_eq,M.minus_zero]

namespace Arithmetic

variable {M} (h : M.Arithmetic) {x y z : A}
include h

theorem one_ne_zero : M.one ≠ M.zero := h.nonzero _

theorem le_zero_iff (x : A) : M.Le x M.zero ↔ x = M.zero := by
  exact ⟨fun e => h.antisymm e (h.zero_le _), fun e => by rw [e]; exact h.zero_le _⟩

theorem one_le (x : A) : M.Le M.one x ↔ x ≠ M.zero :=
  (h.succ_le ..).trans (not_congr (h.le_zero_iff _))

theorem min_of_le (e : M.Le x y) : M.minimum x y = x := by
  obtain ⟨a,rfl⟩ := (h.le_iff ..).mp e
  rw [M.min_eq,h.minus_plus,h.minus_self,h.zero_minus,M.branch_zero]

theorem min_of_ge (e : M.Le y x) : M.minimum x y = y := by
  by_cases a : M.Le x y
  · rw [h.min_of_le a,h.antisymm a e]
  rw [M.min_eq,h.branch_ne a]

theorem positive (e : x ≠ M.zero) : M.minimum x M.one = M.one :=
  h.min_of_ge ((h.one_le x).mpr e)

theorem max_zero (x y : A) : M.maximum x y = M.zero ↔ x = M.zero ∧ y = M.zero := by
  rw [M.max_eq]
  by_cases a : M.Le x y
  · rw [show M.minus x y = M.zero from a,M.branch_zero]
    exact ⟨fun e => ⟨(h.le_zero_iff _).mp (e ▸ a),e⟩, And.right⟩
  rw [h.branch_ne a]
  exact ⟨fun e => (a (e.symm ▸ h.zero_le _)).elim, And.left⟩

theorem bar_iff (x : A) : M.bar x = M.zero ↔ x ≠ M.zero := by
  rw [M.bar_eq]; exact h.one_le _

theorem bar_bound (x : A) : M.Le (M.bar x) M.one := by
  by_cases a : x = M.zero
  · rw [a,M.bar_zero]; exact h.le_self _
  rw [(h.bar_iff _).mpr a]; exact h.zero_le _

theorem sign_nonzero (e : x ≠ M.zero) : M.sign x = M.one := by
  rw [M.sign_eq,h.positive e]

theorem sign_iff (x : A) : M.sign x = M.zero ↔ x = M.zero := by
  by_cases a : x = M.zero
  · rw [a,M.sign_eq,h.min_of_le (h.zero_le _)]
  rw [h.sign_nonzero a]
  exact iff_of_false h.one_ne_zero a

theorem sign_bound (x : A) : M.Le (M.sign x) M.one := by
  by_cases a : x = M.zero
  · rw [(h.sign_iff _).mpr a]; exact h.zero_le _
  rw [h.sign_nonzero a]; exact h.le_self _

theorem pick_left (x y : A) : M.pick (M.pair x y) M.zero = x := by
  rw [M.pick_eq,M.branch_zero,h.left_pair]

theorem pick_right (x y : A) (e : z ≠ M.zero) : M.pick (M.pair x y) z = y := by
  rw [M.pick_eq,h.branch_ne e,h.right_pair]

end Arithmetic
end Model
end Idempotent_Ultrafilters.Higher.PRCode
