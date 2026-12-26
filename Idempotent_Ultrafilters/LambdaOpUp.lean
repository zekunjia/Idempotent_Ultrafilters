module

public import Idempotent_Ultrafilters.LambdaOpRows
public import Idempotent_Ultrafilters.LambdaOpCorrect
public import Idempotent_Ultrafilters.LambdaOpPred

/-! # Upward closure through all internal iterations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op

variable {indexed : Bool}

variable {C : Frame indexed}

variable {A O : C.Num → C.Num → Prop} {p : Op C}

def initial (C : Frame indexed) (A : C.Num → C.Num → Prop) (i : C.Num) :=
  A (C.left i) (C.right i)

theorem initial_eq (a : p.lift.Rows (initial C A) O) (z w : C.Num) :
    sections C O C.zero z w ↔ A z w :=
  (a.1 _).trans (by simp [initial])

theorem section_step (a : p.lift.Rows (initial C A) O) (r z w : C.Num) :
    sections C O (C.succ r) z w ↔ p.opened (sections C O r) z w :=
  (a.2 r _).trans (p.eval_lift _ z w)

theorem sections_up (hu : C.Projects) (d : Binary C O) (a : p.lift.Rows (initial C A) O)
    (k : ∀ z, C.Up (A z)) : ∀ r z, C.Up (sections C O r z) := by
  apply Numeric.induct (P := fun r => ∀ z, C.Up (sections C O r z)) (d.up_test hu)
  · intro z w v e h
    exact (initial_eq a z v).mpr (k z e ((initial_eq a z w).mp h))
  · intro r ih z w v e h
    exact (section_step a r z v).mpr (p.up ih z e ((section_step a r z w).mp h))

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op
