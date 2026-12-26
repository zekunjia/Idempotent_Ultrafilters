module

public import Idempotent_Ultrafilters.ProgramArithmeticHistoryStd

/-! # Reassociating the three arguments of an assignment update -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

def write : PRCode 2 :=
  put.at2 (left.at1 (.get 0)) (pair.at2 (right.at1 (.get 0)) (.get 1))

namespace Model

variable {A : Type} (M : Model A)

def write := M.binary PRCode.write

theorem write_eq (z y : A) : M.write z y =
    M.put (M.left z) (M.pair (M.right z) y) := by
  unfold write binary PRCode.write
  rw [M.run_at2,M.run_at2,M.run_at1,M.run_at1,M.run_get,M.run_get]; rfl

theorem Arithmetic.write_pair {M : Model A} (h : M.Arithmetic) (s i y : A) :
    M.write (M.pair s i) y = M.put s (M.pair i y) := by
  rw [M.write_eq,h.left_pair,h.right_pair]

end Model

theorem std_write (z y : ℕ) :
    standard.write z y = Internal.SatLang.write z.unpair.1 z.unpair.2 y := by
  rw [standard.write_eq,std_pair,std_left,std_right,std_put_pair]

end Idempotent_Ultrafilters.Higher.PRCode
