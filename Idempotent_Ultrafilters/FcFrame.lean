module

public import Idempotent_Ultrafilters.NumericalPure
public import Idempotent_Ultrafilters.FcPureLift
public import Idempotent_Ultrafilters.FcRealOps
public import Idempotent_Ultrafilters.FcNumber

/-! # The numerical frame carried by a typed combinator chain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain

section

variable {rules : ArithmeticRules} {indexed : Bool} (C : Chain rules)

theorem realizes_id : C.carrier.Realizes id := by
  let k : Elem C (Ty.low 2) := C.val C.emptyAssignment (.K 0 0)
  let u := C.constant C.zero
  refine ⟨C.dist (k := 0) k u,fun i => ?_⟩
  exact (C.dist_app (k := 0) k u i).trans (C.constant_app i (apply C 0 N u i))

/-- The numerical laws needed in addition to the combinator semantics.
All operations, including identity and numerical induction, are supplied by the chain. -/
structure Framed (indexed : Bool) : Prop where
  localRules : indexed = false → Lambda.Henkin.Tables.Base C.carrier
  fullRules : indexed = true → ∀ (p q : Lambda.Pure), (∀ x, p.val x = q.val x) →
    ∀ x, C.calc x p = C.calc x q
  positive : ∀ x, x ≠ C.zero → C.binary Primrec.nat_min x (C.succ C.zero) = C.succ C.zero

variable {C}

def Framed.model (d : C.Framed indexed) : Lambda.Henkin.Frame indexed where
  toCarrier := C.carrier
  localRules := d.localRules
  fullRules := d.fullRules
  succ_ne_zero := C.succ_ne_zero
  positive := d.positive
  identity := C.realizes_id
  constant := C.constantReal
  compose := C.composeReal
  pointwise := C.unaryReal
  zip := C.binaryReal
  real_induction := C.real_induction

end

variable (C : Chain)

theorem positive (x : C.Num) (hx : x ≠ C.zero) :
    C.binary Primrec.nat_min x (C.succ C.zero) = C.succ C.zero := by
  obtain ⟨a,rfl⟩ := embed_surjective C N x
  let e : Assignment C.tower [N] := Assignment.cons a C.emptyAssignment
  let n : Term [N] N := .var .here
  have d : Proves [(isZero n).neg] (.eq (Search.imin n Search.one) Search.one) :=
    Search.positive first
  have no : C.Holds e (isZero n).neg := holds_neg.mpr fun b => hx (holds_eq.mp b)
  rw [← C.numeral_succ 0]
  exact holds_eq.mp (proof (e := e) d (by simpa only [List.mem_singleton,forall_eq] using no))

theorem indexedFrame : C.Framed true where
  localRules := by simp
  fullRules _ := C.arith
  positive := C.positive

def frame : Lambda.Henkin.Frame := C.indexedFrame.model

theorem frame_numeral (i : ℕ) :
    C.frame.toCarrier.calc (fun _ => C.zero) (Lambda.Pure.num i) = C.numeral i :=
  C.calc_num (fun _ => C.zero) i

end Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain
