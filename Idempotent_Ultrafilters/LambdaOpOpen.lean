module

public import Idempotent_Ultrafilters.LambdaOp
public import Idempotent_Ultrafilters.LambdaOpenCode

/-! # Interpreting numerical operations by upward closed regions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op

variable {indexed : Bool}

variable {C : Frame indexed}

def opened (O : C.Num → C.Num → Prop) : Op C → C.Num → C.Num → Prop
  | .test P _, z, _ => P z
  | .read, z, w => O z w
  | .neg p, z, w => ∀ v, C.Prefix w v → ¬ p.opened O z v
  | .conj p q, z, w => p.opened O z w ∧ q.opened O z w
  | .ex p, z, w => ∃ m, p.opened O (C.pair z m) w
  | .pre f _ p, z, w => p.opened O (f z) w

theorem up (p : Op C) {O : C.Num → C.Num → Prop} (h : ∀ z, C.Up (O z))
    (z : C.Num) : C.Up (p.opened O z) := by
  induction p generalizing z with
  | test => exact fun _ _ _ d => d
  | read => exact h z
  | neg p => exact C.avoid_up (p.opened O z)
  | conj _ _ ih jh => exact (ih z).inter (jh z)
  | ex _ ih =>
    rintro w v e ⟨m, a⟩
    exact ⟨m, ih _ e a⟩
  | pre f _ _ ih => exact ih (f z)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op
