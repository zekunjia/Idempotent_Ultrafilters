module

public import Idempotent_Ultrafilters.LambdaNumericOrder

/-! # Coding an extra numerical argument by a single number -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}


variable {C : Frame indexed} {x y : Args C Γ → C.Num}

theorem Poly.pair (a : Poly C Γ x) (b : Poly C Γ y) :
    Poly C Γ fun e => C.pair (x e) (y e) := a.binary Primrec₂.natPair b

theorem Poly.left (a : Poly C Γ x) : Poly C Γ fun e => C.left (x e) :=
  a.unary (Primrec.fst.comp Primrec.unpair)

theorem Poly.right (a : Poly C Γ x) : Poly C Γ fun e => C.right (x e) :=
  a.unary (Primrec.snd.comp Primrec.unpair)

/-- A binary predicate which can be tested in the numerical sort. -/
def Binary (C : Frame indexed) (P : C.Num → C.Num → Prop) : Prop :=
  Numeric C [N,N] (fun e => P e.1.2 e.2)

theorem Binary.on {P : C.Num → C.Num → Prop} (d : Binary C P) (a : Poly C Γ x)
    (b : Poly C Γ y) : Numeric C Γ fun e => P (x e) (y e) :=
  Numeric.sub_two (P := P) d a b

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
