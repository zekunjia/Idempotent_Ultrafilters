module

public import Idempotent_Ultrafilters.ProgramArithmeticBase

/-! # Bounded search, with a bound returned when the test never succeeds -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

/-- The test has two arguments: a fixed parameter and the candidate index. -/
def find (p : PRCode 2) : PRCode 2 :=
  byRight .zero (choose.at3 (p.at2 (.get 2) (.get 1)) (.get 1) (succ.at1 (.get 1)))

namespace Model

variable {A : Type} (M : Model A)

def find (p : PRCode 2) := M.binary (PRCode.find p)

theorem find_zero (p : PRCode 2) (x : A) : M.find p x M.zero = M.zero :=
  (M.byRight_zero ..).trans (M.run_zero _)

theorem find_succ (p : PRCode 2) (x n : A) :
    M.find p x (M.succ n) = M.branch (M.binary p x (M.find p x n))
      (M.find p x n) (M.succ (M.find p x n)) := by
  unfold find PRCode.find
  rw [M.byRight_succ,ternary,M.run_at3,M.run_at2,M.run_at1,M.run_get,M.run_get,M.unary_succ]
  rfl

namespace Arithmetic

variable {M} (h : M.Arithmetic) {x y : A}
include h

theorem le_of_lt (e : M.Lt x y) : M.Le x y := ((h.lt_iff ..).mp e).1

theorem lt_of_ne (e : M.Le x y) (a : x ≠ y) : M.Lt x y := fun d => a (h.antisymm e d)

theorem find_bounds (p : PRCode 2) (x n : A) :
    M.Le (M.find p x n) n ∧ (M.find p x n = n ∨ M.binary p x (M.find p x n) = M.zero) := by
  have f : M.Computed (M.find p x) := Computed.binary (PRCode.find p) (.const _) .id
  refine h.induct (P := fun i =>
    M.Le (M.find p x i) i ∧ (M.find p x i = i ∨ M.binary p x (M.find p x i) = M.zero))
    ((f.le .id).and ((f.eq .id).or ((Computed.binary p (.const _) f).eq (.const _)))) ?_ ?_ n
  · rw [M.find_zero]; exact ⟨h.le_self _,.inl rfl⟩
  intro i ih
  rw [M.find_succ]
  by_cases a : M.binary p x (M.find p x i) = M.zero
  · rw [a,M.branch_zero]; exact ⟨h.trans ih.1 (h.le_succ _),.inr a⟩
  rw [h.branch_ne a,ih.2.resolve_right a]
  exact ⟨h.le_self _,.inl rfl⟩

theorem find_le {p : PRCode 2} (e : M.binary p x y = M.zero) (n : A) :
    M.Le (M.find p x n) y := by
  refine h.induct (P := fun i => M.Le (M.find p x i) y)
    ((Computed.binary (PRCode.find p) (.const _) .id).le (.const _)) ?_ ?_ n
  · rw [M.find_zero]; exact h.zero_le _
  intro i ih
  rw [M.find_succ]
  by_cases a : M.binary p x (M.find p x i) = M.zero
  · rw [a,M.branch_zero]; exact ih
  rw [h.branch_ne a,h.succ_le]
  exact h.lt_of_ne ih fun u => a (by rw [u,e])

theorem find_hit {p : PRCode 2} (e : M.binary p x y = M.zero) :
    M.binary p x (M.find p x y) = M.zero := by
  rcases (h.find_bounds p x y).2 with a|a
  · rwa [a]
  exact a

theorem find_miss {p : PRCode 2} {n : A} (a : M.Lt y (M.find p x n)) :
    M.binary p x y ≠ M.zero := fun e => a (h.find_le e n)

end Arithmetic
end Model
end Idempotent_Ultrafilters.Higher.PRCode
