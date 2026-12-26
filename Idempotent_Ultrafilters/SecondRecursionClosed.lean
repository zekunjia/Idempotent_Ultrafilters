module

public import Idempotent_Ultrafilters.ProgramJumpTests
public import Idempotent_Ultrafilters.SecondProgramLibrary

/-! # The two-sorted equivalence over a complete finite library -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open PRCode.Vocabulary (machines machines_all)

/-- All entry points include their recursive dependencies. The library is
valid over every standard number domain, independently of its set sort. -/
theorem closed_recursion_truth_iff_omega :
    ∃ extra, let H := Programs.lines machines Programs.heads extra
             (∀ q ∈ H, ∀ D : Set (Set ℕ), q.holds (System.onNaturals D) [] []) ∧
             Ground.Proof H (truth.iff omega) := by
  obtain ⟨extra,d⟩ := Programs.closed_truth_iff_omega (V := machines) machines_all
  exact ⟨extra,fun q m D => Programs.lines_sound machines Programs.heads extra D q m,d⟩

end Idempotent_Ultrafilters.Higher.Second
