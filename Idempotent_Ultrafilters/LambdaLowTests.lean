module

public import Idempotent_Ultrafilters.FcFiniteTestList
public import Idempotent_Ultrafilters.LambdaLowEraseBase

/-! # Numerical tests use only the numerical quantified sort -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

open Henkin

theorem lambdaForm_local (p : FiniteTest) : LocalForm (FiniteTest.lambdaForm p) := by
  have n : Small N := .inl rfl
  refine ⟨n,n,n,n,?_⟩
  induction p <;> simp_all only [FiniteTest.matrix,FiniteTest.lambdaEq,LocalForm,and_self]

theorem lambdaList_local (l : List FiniteTest) : LocalForm (FiniteTest.lambdaList l) := by
  induction l with
  | nil => exact ⟨trivial,trivial⟩
  | cons p _ ih => exact ⟨lambdaForm_local p,ih⟩

end Idempotent_Ultrafilters.Higher.Lambda.Low
