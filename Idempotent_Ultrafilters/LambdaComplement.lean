module

public import Idempotent_Ultrafilters.LambdaComplementBase
public import Idempotent_Ultrafilters.LambdaFrameCore
public import Idempotent_Ultrafilters.NumericalOpposite

/-! # Complementation above an arbitrary bound in a deciding chain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain

variable {C : Chain} {u : Elem C F}

theorem Framed.tests {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
    {u : Elem C F} (d : C.Framed indexed) (h : C.Free u) : d.model.FilterTests u :=
  ⟨fun hx k => h.unbounded hx k, fun hx hy => h.intersection hx hy, fun hx => h.complement hx⟩

theorem Free.tests (h : C.Free u) : C.frame.FilterTests u :=
  C.indexedFrame.tests h

/-- Agreement with the complement above a (possibly nonstandard) bound
forces opposite decisions. -/
theorem Free.opposite (h : C.Free u) (x y : Elem C R) (k : C.Num)
    (op : ∀ i, C.binary Primrec.nat_sub i k ≠ C.zero →
      (apply C x i = C.zero ↔ apply C y i ≠ C.zero)) :
    apply C u x = C.zero ↔ apply C u y ≠ C.zero :=
  h.tests.opposite x y k op

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain
