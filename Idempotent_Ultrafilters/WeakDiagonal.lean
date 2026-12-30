module

public import Idempotent_Ultrafilters.WeakDiagonalPair
public import Idempotent_Ultrafilters.ProgramArithmeticStandard
public import Idempotent_Ultrafilters.TriangularPair

/-! # Compatibility of the internal diagonal programs with triangular coding -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

@[simp] theorem std_diagStart (n : ℕ) : standard.diagStart n = Triangular.start n := by
  induction n with
  | zero => exact standard.diagStart_zero
  | succ n ih =>
    rw [← std_succ n,standard.diagStart_succ,std_plus,ih,std_succ,Triangular.step,Nat.add_assoc]

@[simp] theorem std_diagPair (i j : ℕ) : standard.diagPair i j = Triangular.pair i j := by
  rw [standard.diagPair_eq,std_plus,std_plus,std_diagStart,Triangular.pair]

@[simp] theorem std_diagLeft (n : ℕ) : standard.diagLeft n = (Triangular.unpair n).1 := by
  have e := standard_arithmetic.diagLeft_pair (Triangular.unpair n).1 (Triangular.unpair n).2
  rwa [std_diagPair,Triangular.pair_unpair] at e

@[simp] theorem std_diagRight (n : ℕ) : standard.diagRight n = (Triangular.unpair n).2 := by
  have e := standard_arithmetic.diagRight_pair (Triangular.unpair n).1 (Triangular.unpair n).2
  rwa [std_diagPair,Triangular.pair_unpair] at e

namespace Model

variable {A : Type} (M : Model A)

/-- Standard numerals in a possibly nonstandard program model. -/
def std : ℕ → A
  | 0 => M.zero
  | i+1 => M.succ (std i)

theorem std_zero : M.std 0 = M.zero := rfl
theorem std_succ (i : ℕ) : M.std (i+1) = M.succ (M.std i) := rfl

theorem plus_std (i j : ℕ) : M.plus (M.std i) (M.std j) = M.std (i + j) := by
  induction j with
  | zero => exact M.plus_zero _
  | succ j ih => rw [M.std_succ,M.plus_succ,ih]; rfl

theorem diagStart_std (i : ℕ) : M.diagStart (M.std i) = M.std (Triangular.start i) := by
  induction i with
  | zero => exact M.diagStart_zero
  | succ i ih =>
    rw [M.std_succ,M.diagStart_succ,ih,← M.std_succ,M.plus_std,Triangular.step,Nat.add_assoc]

namespace Arithmetic

variable {M}

theorem diagPair_std (_h : M.Arithmetic) (i j : ℕ) :
    M.diagPair (M.std i) (M.std j) = M.std (Triangular.pair i j) := by
  rw [M.diagPair_eq,M.plus_std,M.diagStart_std,M.plus_std,Triangular.pair]

theorem diagLeft_std (h : M.Arithmetic) (n : ℕ) :
    M.diagLeft (M.std n) = M.std (Triangular.unpair n).1 := by
  have e := h.diagLeft_pair (M.std (Triangular.unpair n).1) (M.std (Triangular.unpair n).2)
  rwa [h.diagPair_std,Triangular.pair_unpair] at e

theorem diagRight_std (h : M.Arithmetic) (n : ℕ) :
    M.diagRight (M.std n) = M.std (Triangular.unpair n).2 := by
  have e := h.diagRight_pair (M.std (Triangular.unpair n).1) (M.std (Triangular.unpair n).2)
  rwa [h.diagPair_std,Triangular.pair_unpair] at e

end Arithmetic
end Model

end Idempotent_Ultrafilters.Higher.PRCode
