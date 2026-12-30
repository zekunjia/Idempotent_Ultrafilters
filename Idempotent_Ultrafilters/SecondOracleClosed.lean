module

public import Idempotent_Ultrafilters.SecondOracleCalibration
public import Idempotent_Ultrafilters.SecondRecursionClosed
import all Idempotent_Ultrafilters.SecondProgramLibrary

/-! # Tower comparison using only a closed finite library of recursion equations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Oracle

open PRCode.Vocabulary (machines machines_all)
open Fc.Programs (Head Checked Valid alphabet selected)
open Second.Programs

noncomputable def entryPoints : List Head :=
  alphabet System.tests ++ .binary Primrec₂.natPair :: formHeads comparison

/-- One library supports the simultaneous comparison. Its extra symbols
are reserved away from the heads of all three tower sentences. -/
theorem closed_comparison :
    ∃ extra, let H := lines machines entryPoints extra
             (∀ q ∈ H, ∀ D : Set (Set ℕ), q.holds (System.onNaturals D) [] []) ∧
             Ground.Proof H comparison := by
  suffices ∃ extra, Ground.Proof (lines machines entryPoints extra) comparison by
    obtain ⟨extra,d⟩ := this
    exact ⟨extra,fun q m D => lines_sound _ _ _ D q m,d⟩
  apply Programs.finite
  intro S s d
  have e : Checked machines (ops (reserved entryPoints) S) (alphabet System.tests) := by
    intro r m
    apply d
    apply Or.imp_right _ m
    intro u
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp u
    exact List.mem_map.mpr ⟨t,List.mem_append.mpr (.inl mt),rfl⟩
  have b : (Valid.model e.valid).Arithmetic :=
    arithmetic_rewire (R := reserved entryPoints)
      (U := selected machines (ops (reserved entryPoints) S)) e.valid s
  exact compare_towers.sound S s ((tests_iff S).mpr (e.transfer S.carrier b machines_all))

end Idempotent_Ultrafilters.Higher.Second.Oracle
