module

public import Idempotent_Ultrafilters.LambdaTwins
public import Idempotent_Ultrafilters.LambdaOpenLogic

/-! # Open approximations cannot give a free-ultrafilter decision -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

theorem Approx.disagree {C : Frame indexed} {u : C.Functional} {P : C.Num → C.Real → Prop}
    (a : C.Approx P) (hu : C.Free u) (i : C.Num) :
    ∃ X : C.Real, C.Bits X ∧ ¬ (C.answer u X = C.zero ↔ P i X) := by
  obtain ⟨O, D, _, t, d, up, den, agree⟩ := a
  obtain ⟨p, _, dec⟩ := C.decision_dense (O i) C.zero
  obtain ⟨X, Y, bx, bitY, ax, ay, dx, dy, opposite⟩ := twins hu p d up den
  have fixed (Z) (bits : C.Bits Z) (along : C.Along p Z) (hits : ∀ j, C.Hits Z (D j)) :
      P i Z ↔ O i p := by
    rw [agree Z bits hits i]
    refine ⟨fun h => dec.resolve_right fun no => ?_, fun yes => ⟨p, along, yes⟩⟩
    exact (hits_avoid (t i) ⟨p, along, dec⟩).mpr ⟨p, along, no⟩ h
  by_cases hx : C.answer u X = C.zero ↔ P i X
  · refine ⟨Y, bitY, fun hy => ?_⟩
    have same := (hx.trans (fixed X bx ax dx)).trans (hy.trans (fixed Y bitY ay dy)).symm
    exact iff_not_self (same.symm.trans opposite)
  · exact ⟨X, bx, hx⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
