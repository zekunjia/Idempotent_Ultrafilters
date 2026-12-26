module

public import Idempotent_Ultrafilters.FcOmega
public import Idempotent_Ultrafilters.FcElementaryFinite
public import Idempotent_Ultrafilters.NumericalTableDomain

/-! # Satisfaction and diagonal jumps over finite numerical laws -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Lambda.Henkin (Frame FiniteTest)
open Lambda.Henkin.Tables

/-- The elementary calculus only needs the finite arithmetic tests for the
base, syntax, domain, short traces and the two specialized programs. -/
noncomputable def omegaTests : List (Form []) :=
  [fcBase, fcSyntax, fcDomain, FiniteTest.fcList Frame.traceTests,
    FiniteTest.fcList Frame.jumpTests]

theorem omegaTests_standard (e : Env []) : ∀ p ∈ omegaTests, p.holds e := by
  simp only [omegaTests,List.forall_mem_cons]
  exact ⟨standard_fcBase e,standard_fcSyntax e,standard_fcDomain e,
    (FiniteTest.standard_fcList _ e).mpr Frame.standard_traceTests,
    (FiniteTest.standard_fcList _ e).mpr Frame.standard_jumpTests,List.forall_mem_nil _⟩

theorem sat_iff_omega_from_finite_tests :
    BasicProof omegaTests (truthSets.iff omegaJumps) := by
  unfold omegaTests
  apply Henkin.complete_finite
  intro C f _ prem
  have dom := (holds_fcDomain C).mp (prem fcDomain (by simp))
  have tr := (FiniteTest.holds_fcList C Frame.traceTests).mp (prem _ (by simp))
  have j := (FiniteTest.holds_fcList C Frame.jumpTests).mp (prem _ (by simp))
  let _ : f.model.DomainLaws := ⟨fun _ => dom⟩
  let _ : f.model.ShortTraces := f.model.shortTraces_of_tests tr
  let _ : f.model.JumpLaws := f.model.jumpLaws_of_tests j
  rw [Henkin.Chain.holds_iff,f.holds_truthSets,f.holds_omegaJumps]
  exact f.model.sat_iff_omega

end Idempotent_Ultrafilters.Higher.Fc
