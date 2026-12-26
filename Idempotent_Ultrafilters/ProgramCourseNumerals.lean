module

public import Idempotent_Ultrafilters.ProgramArithmeticStandard

/-! # Constant programs in arbitrary arity -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

def num {n : ℕ} : ℕ → PRCode n
  | 0 => .zero
  | i+1 => succ.at1 (num i)

namespace Model

variable {A : Type} (M : Model A)

def num : ℕ → A
  | 0 => M.zero
  | i+1 => M.succ (num i)

@[simp] theorem num_zero : M.num 0 = M.zero := rfl
theorem num_succ (i : ℕ) : M.num (i+1) = M.succ (M.num i) := rfl

@[simp] theorem run_num {n : ℕ} (i : ℕ) (x : Fin n → A) : M.run (PRCode.num i) x = M.num i := by
  induction i with
  | zero => exact M.run_zero x
  | succ i ih => rw [PRCode.num,M.run_at1,ih,M.unary_succ,M.num_succ]

theorem Arithmetic.num_injective {M : Model A} (h : M.Arithmetic) : Function.Injective M.num := by
  intro i
  induction i with
  | zero =>
    rintro (_|j) d
    · rfl
    · exact (h.nonzero _ d.symm).elim
  | succ i ih =>
    rintro (_|j) d
    · exact (h.nonzero _ d).elim
    · exact congrArg Nat.succ (ih (h.injective d))

end Model

@[simp] theorem std_num (i : ℕ) : standard.num i = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [standard.num_succ,std_succ,ih]

end Idempotent_Ultrafilters.Higher.PRCode
