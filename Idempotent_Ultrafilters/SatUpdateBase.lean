module

public import Idempotent_Ultrafilters.SatNum
public import Idempotent_Ultrafilters.LambdaOpNum

/-! # Disjoint registers for the oracle and satisfaction entries -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}


variable (C : Frame indexed)

def oracle (n : C.Num) := C.pair C.zero n

def cell (p s : C.Num) := C.pair (C.numeral 1) (C.pair p (C.trim p s))


variable {C : Frame indexed} {Γ : Ctx} {x y : Args C Γ → C.Num}

theorem Poly.oracle (a : Poly C Γ x) : Poly C Γ fun e => C.oracle (x e) :=
  (Poly.const C.zero).pair a

theorem Poly.cell (a : Poly C Γ x) (b : Poly C Γ y) :
    Poly C Γ fun e => C.cell (x e) (y e) :=
  (Poly.const (C.numeral 1)).pair (a.pair (a.trim b))

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
