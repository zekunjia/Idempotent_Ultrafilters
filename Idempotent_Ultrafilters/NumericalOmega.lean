module

public import Idempotent_Ultrafilters.LambdaRankedBase
public import Idempotent_Ultrafilters.JumpDefine

/-! # An internal tower of diagonal oracle jumps -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {C : Frame indexed} {Γ Δ Θ : Ctx} {σ τ : Ty}

variable (C)

/-- Each successor uses the same fixed certificate-and-fuel verifier.
Both the program index and the input are the queried number. -/
def TowerJump (A : C.Num → Prop) (t : C.Real) : Prop :=
  (∀ z, C.column t C.zero z ↔ A z) ∧
  ∀ r z, C.column t (C.succ r) z ↔ C.jump (C.column t r) Internal.Jump.Verification.step z

def OmegaJumps : Prop :=
  ∀ b : C.Real, ∃ t, C.TowerJump (fun n => C.read b n = C.zero) t

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
