module

public import Idempotent_Ultrafilters.NumericalPure
public import Idempotent_Ultrafilters.LambdaPolynomials
public import Idempotent_Ultrafilters.LambdaSearchLimit
public import Idempotent_Ultrafilters.LambdaZeros

/-! # The numerical frame attached to a lambda chain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain

variable {rules : ArithmeticRules} (C : Chain rules)

theorem represent {g : C.Num → C.Num}
    (p : Poly C [N] (fun v => g v.2)) : C.frameCarrier.Realizes g := by
  obtain ⟨f,_,he⟩ := p.curry
  exact ⟨f (),he ()⟩

/-- The indexed and the elementary interpretation use the same operations
and the same proof of closure under real-valued maps. -/
structure Framed (indexed : Bool) : Prop where
  localRules : indexed = false → Tables.Base C.frameCarrier
  fullRules : indexed = true → ∀ (p q : Pure), (∀ x, p.val x = q.val x) →
    ∀ x, C.frameCarrier.calc x p = C.frameCarrier.calc x q
  positive : ∀ x, x ≠ C.zero → C.binary Primrec.nat_min x (C.succ C.zero) = C.succ C.zero

abbrev Framed.model {C : Chain rules} {indexed : Bool} (d : C.Framed indexed) :
    Frame indexed where
  toCarrier := C.frameCarrier
  localRules := d.localRules
  fullRules := d.fullRules
  succ_ne_zero := C.succ_ne_zero
  positive := d.positive
  identity := represent C Poly.last
  constant x := represent C (.const x)
  compose a b := represent C ((Poly.const a).app ((Poly.const b).app Poly.last))
  pointwise h a := represent C ((Poly.const (C.prim h)).app ((Poly.const a).app Poly.last))
  zip h a b := represent C (((Poly.const (C.bin h)).app ((Poly.const a).app Poly.last)).app
    ((Poly.const b).app Poly.last))
  real_induction := C.real_induction

theorem indexedFrame (C : Chain) : C.Framed true where
  localRules := by simp
  fullRules _ := C.arith
  positive := C.positive

abbrev frame (C : Chain) : Frame := C.indexedFrame.model

def numeral (n : ℕ) : C.Num := C.frameCarrier.calc (fun _ => C.zero) (Pure.num n)

@[simp] theorem frame_numeral (C : Chain) (n : ℕ) : C.frame.numeral n = C.numeral n := rfl

@[simp] theorem numeral_zero : C.numeral 0 = C.zero := rfl

theorem numeral_succ (n : ℕ) : C.numeral (n+1) = C.succ (C.numeral n) := rfl

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain
