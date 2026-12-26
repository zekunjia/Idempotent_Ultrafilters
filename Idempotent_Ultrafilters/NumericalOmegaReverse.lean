module

public import Idempotent_Ultrafilters.NumericalOmegaProject
public import Idempotent_Ultrafilters.NumericalDiagonal
public import Idempotent_Ultrafilters.NumericalOmegaForward
public import Idempotent_Ultrafilters.SatFromTruth

/-! # Uniform compositional truth from a diagonal jump tower -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {C : Frame indexed} [C.ShortTraces] [C.JumpLaws] {Γ Δ Θ : Ctx} {σ τ : Ty}

/-- The row for stage r is read from level r+1. No induction outside
the model along its possibly nonstandard ordering is required. -/
theorem TowerJump.rows {A : C.Num → Prop} {t : C.Real} (h : C.TowerJump A t) :
    ∃ Y, Binary C Y ∧ C.update.Rows (fun z => A (C.right z)) Y := by
  let c := stageMachine.code
  let Y := fun r z => C.column t (C.succ r) (C.atStage (C.numeral c) r z)
  refine ⟨Y,?_,?_,?_⟩
  · have a : Poly C [N,N] (fun _ => C.numeral c) := Poly.const _
    exact Numeric.column t Poly.last.wk.succ
      (a.binary indexNat_pr (a.pair (Poly.last.wk.pair Poly.last)))
  · intro z
    exact (h.2 C.zero _).trans ((C.stage_program _ C.zero z).trans
      ((C.stage_base _ _ z).trans (h.1 _)))
  · intro r z
    exact (h.2 (C.succ r) _).trans ((C.stage_program _ (C.succ r) z).trans
      (C.stage_succ _ _ r z))

theorem OmegaJumps.sat [C.DomainLaws] (h : C.OmegaJumps) : C.SatAll := by
  intro b
  obtain ⟨t,ht⟩ := h b
  obtain ⟨Y,y,r⟩ := ht.rows
  exact satisfaction_of_rows h.projects y r

theorem sat_iff_omega (C : Frame indexed) [C.SyntaxLaws] [C.DomainLaws]
    [C.ShortTraces] [C.JumpLaws] : C.SatAll ↔ C.OmegaJumps :=
  ⟨SatAll.omega,OmegaJumps.sat⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
