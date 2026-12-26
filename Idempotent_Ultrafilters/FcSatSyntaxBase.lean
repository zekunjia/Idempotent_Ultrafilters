module

public import Idempotent_Ultrafilters.FcFrame
public import Idempotent_Ultrafilters.FcTruth
public import Idempotent_Ultrafilters.LambdaRankedBase

/-! # Addresses and table lookups in the numerical frame of a combinator chain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain

variable {Γ : Ctx}

namespace Framed

variable {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
  {e : Assignment C.tower Γ} (d : C.Framed indexed)

theorem val_satNum (n : ℕ) : C.val e (.num n) = d.model.numeral n :=
  C.numeral_calc n

theorem val_pair (s i : Term Γ N) :
    C.val e (pair s i) = d.model.pair (C.val e s) (C.val e i) := rfl

theorem holds_lookup (T : Term Γ R) (p s : Term Γ N) :
    C.Holds e (lookup T p s) ↔ d.model.column (C.val e T) (C.val e p) (C.val e s) :=
  holds_eq (x := T.atNum (pair p s)) (y := .num 0)

end Framed

variable {C : Chain} {e : Assignment C.tower Γ}

theorem val_satNum (n : ℕ) : C.val e (.num n) = C.frame.numeral n :=
  C.indexedFrame.val_satNum n

theorem val_pair (s i : Term Γ N) :
    C.val e (pair s i) = C.frame.pair (C.val e s) (C.val e i) := C.indexedFrame.val_pair s i

theorem holds_lookup (T : Term Γ R) (p s : Term Γ N) :
    C.Holds e (lookup T p s) ↔ C.frame.column (C.val e T) (C.val e p) (C.val e s) :=
  C.indexedFrame.holds_lookup T p s

end Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain
