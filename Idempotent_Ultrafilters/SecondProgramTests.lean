module

public import Idempotent_Ultrafilters.SecondProgramInduction
public import Idempotent_Ultrafilters.SecondProgramCompact

/-! # A two-sorted proof with only finitely many defining equations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Programs

open Lambda.Henkin (Carrier FiniteTest)
open PRCode (Vocabulary)

def Adequate (V : Vocabulary) : Prop :=
  ∀ {C : Carrier} {M : PRCode.Model C.Num}, V.Implements C M → M.Arithmetic →
    ∀ t ∈ System.tests, FiniteTest.Valid C t

theorem truth_iff_omega {V : Vocabulary} (a : Adequate V) :
    ∃ H : List Form, (∀ q ∈ H, Scheme V q) ∧ Ground.Proof H (truth.iff omega) := by
  apply Ground.finite_inputs
  intro S s h
  have d : Fc.Programs.Valid V (ops V S) := valid_of_holds h
  exact Ground.Proof.sound Second.truth_iff_omega S s
    ((tests_iff S).mpr (a (implements d) (arithmetic d s)))

end Idempotent_Ultrafilters.Higher.Second.Programs
