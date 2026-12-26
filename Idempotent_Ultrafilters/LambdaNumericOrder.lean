module

public import Idempotent_Ultrafilters.LambdaOrder

/-! # Substituting internal arguments into numerical tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {C : Frame indexed} {x y : Args C Γ → C.Num}

theorem Poly.le (a : Poly C Γ x) (b : Poly C Γ y) :
    Numeric C Γ fun e => C.LE (x e) (y e) :=
  Numeric.zero (a.binary Primrec.nat_sub b)

theorem Poly.lt (a : Poly C Γ x) (b : Poly C Γ y) :
    Numeric C Γ fun e => C.LT (x e) (y e) := (b.le a).neg

theorem Numeric.sub_one {P : C.Num → Prop} (d : Numeric C [N] fun e => P e.2)
    (a : Poly C Γ x) : Numeric C Γ fun e => P (x e) := by
  apply d.pre (Δ := Γ) (fun e => ((),x e))
  intro t v
  cases v with
  | zero => exact a
  | succ v => nomatch v

theorem Numeric.sub_two {P : C.Num → C.Num → Prop}
    (d : Numeric C [N,N] fun e => P e.1.2 e.2) (a : Poly C Γ x) (b : Poly C Γ y) :
    Numeric C Γ fun e => P (x e) (y e) := by
  apply d.pre (Δ := Γ) (fun e => (((),x e),y e))
  intro t v
  cases v with
  | zero => exact b
  | succ v =>
    cases v with
    | zero => exact a
    | succ v => nomatch v

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
