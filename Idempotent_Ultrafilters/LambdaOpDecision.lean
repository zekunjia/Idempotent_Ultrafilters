module

public import Idempotent_Ultrafilters.LambdaGeneric
public import Idempotent_Ultrafilters.LambdaOpNum
public import Idempotent_Ultrafilters.LambdaOpLift

/-! # Dense decisions for every subexpression at all stages -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op

variable {indexed : Bool}

variable {C : Frame indexed}

def sections (C : Frame indexed) (O : C.Num → C.Num → Prop) (r z w : C.Num) :=
  O r (C.pair z w)

variable {O : C.Num → C.Num → Prop}

theorem opened_test (p : Op C) (hu : C.Projects) (a : Binary C O) :
    Binary C fun i => p.opened (sections C O (C.left i)) (C.right i) := by
  have d := p.lift.test_eval (Γ := [N,N]) hu (Y := fun e => O (C.left e.1.2))
    (a.on Poly.last.wk.wk.left Poly.last) (Poly.last.wk.right.pair Poly.last)
  exact d.congr fun _ => p.eval_lift _ _ _

theorem decide (p : Op C) (hu : C.Projects) (a : Binary C O)
    (up : ∀ r z, C.Up (sections C O r z)) :
    C.Generic fun X => ∀ r z, C.Hits X (C.Decision (p.opened (sections C O r) z)) := by
  apply (Frame.Generic.decide hu (p.opened_test hu a) (fun i => p.up (up _) _)).mono
  intro X h r z
  simpa only [Frame.left_pair,Frame.right_pair] using h (C.pair r z)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op
