module

public import Idempotent_Ultrafilters.LambdaLeafTest
public import Idempotent_Ultrafilters.LambdaOpenCode

/-! # Exact open approximations of leaves at arbitrary internal addresses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.VarTree

variable {indexed : Bool}

variable {C : Frame indexed}

/-- No exceptional set is needed: the open predicate agrees on every input. -/
theorem leaves_approx (hu : C.Projects) (c : C.Real) : C.Approx (leaves c) :=
  ⟨leafRegion c,fun _ _ => C.zero = C.zero,leafRegion_binary hu c,leafRegion_up c,
    Numeric.zero (Poly.const C.zero),fun _ _ _ _ _ => rfl,
    fun _ p => ⟨p,C.prefix_refl p,rfl⟩,fun X _ _ t => leaves_iff c t X⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.VarTree
