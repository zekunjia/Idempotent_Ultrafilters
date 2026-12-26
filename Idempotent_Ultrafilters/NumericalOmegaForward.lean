module

public import Idempotent_Ultrafilters.NumericalOmega
public import Idempotent_Ultrafilters.NumericalSatProjection
public import Idempotent_Ultrafilters.SatIterations
public import Idempotent_Ultrafilters.LambdaDefPR

/-! # Iterating the diagonal jump by a single satisfaction table -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

/-- The iteration starts at the unchanged oracle. Its successor clause
evaluates the certificate-and-fuel formula on the preceding column. -/
theorem SatAll.omega {C : Frame indexed} [C.SyntaxLaws] (h : C.SatAll) : C.OmegaJumps := by
  have proj : C.Projects := ⟨C.project_of_sat h⟩
  intro b
  let p := Op.ofJump C Internal.Jump.Verification.step
  obtain ⟨t,r,s⟩ := p.table proj h.iterations
    (A := fun i => C.read b i = C.zero) (Numeric.zero (Poly.read b Poly.last))
  exact ⟨t,r,fun i z => (s i z).trans (Op.eval_ofJump C _ _ z)⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
