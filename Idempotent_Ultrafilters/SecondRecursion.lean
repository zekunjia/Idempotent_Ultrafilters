module

public import Idempotent_Ultrafilters.ProgramJumpTests
public import Idempotent_Ultrafilters.SecondProgramTests

/-! # Two-sorted equivalence from numerical defining equations alone -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open Lambda.Henkin

open PRCode.Vocabulary

/-- The numerical hypotheses here are finitely many closed recursion,
composition and naming equations. The jump tests are not among them. -/
theorem recursion_truth_iff_omega :
    ∃ H : List Form, (∀ q ∈ H, Programs.Scheme machines q) ∧
      (∀ q ∈ H, ∀ D : Set (Set ℕ), q.holds (System.onNaturals D) [] []) ∧
      Ground.Proof H (truth.iff omega) := by
  obtain ⟨H,d,e⟩ := Programs.truth_iff_omega (V := machines) machines_all
  exact ⟨H,d,fun q m => Programs.Scheme.sound (d q m),e⟩

end Idempotent_Ultrafilters.Higher.Second
