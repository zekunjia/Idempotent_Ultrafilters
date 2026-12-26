module

public import Idempotent_Ultrafilters.FcOmegaSyntax
public import Idempotent_Ultrafilters.NumericalOmegaReverse

/-! # Equivalence of satisfaction and diagonal jumps in the indexed calculus -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

theorem sat_iff_omega :
    Proves [] (truthSets.iff omegaJumps) := by
  apply Henkin.complete
  intro C e _
  rw [Henkin.Chain.holds_iff,Henkin.Chain.holds_truthSets,Henkin.Chain.holds_omegaJumps]
  exact C.frame.sat_iff_omega

end Idempotent_Ultrafilters.Higher.Fc
