module

public import Idempotent_Ultrafilters.SatIterations
public import Idempotent_Ultrafilters.SatFromTruth
public import Idempotent_Ultrafilters.LambdaDefPR

/-! # Satisfaction and ranked truth on arbitrary numerical domains -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

open Internal

variable {C : Frame} {A : C.Num → Prop} {T : C.Real}


theorem Clauses.ranked (h : C.Clauses A T) (hu : C.Projects) : ∃ t, C.Ranked A t := by
  obtain ⟨p,e⟩ := C.jump_expression (DefFn.primrec C) Internal.Jump.Prefix.step
  obtain ⟨Y,y,b,g⟩ := h.iterate hu p (.probe (.right .arg))
  obtain ⟨t,rfl⟩ := y.columns
  refine ⟨t,?_,fun r z => (g r z).trans (e _ _ z)⟩
  intro z
  refine (b z).trans ?_
  rw [run,value_right,value_arg]
  exact Iff.rfl

theorem SatAll.truth (h : C.SatAll) (hu : C.Projects) : C.Truth := by
  intro B
  obtain ⟨_,_,a⟩ := h B
  exact a.ranked hu

theorem satAll_iff (hu : C.Projects) : C.SatAll ↔ C.Truth :=
  ⟨fun h => h.truth hu,fun h => h.satAll hu⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
