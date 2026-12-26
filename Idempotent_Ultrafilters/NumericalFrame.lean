module

public import Idempotent_Ultrafilters.NumericalTables

/-! # The numerical and real operations used by internal approximation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

structure Frame (indexed : Bool := true) extends Carrier where
  localRules : indexed = false → Tables.Base toCarrier
  fullRules : indexed = true → ∀ (p q : Pure), (∀ x, p.val x = q.val x) →
    ∀ x, toCarrier.calc x p = toCarrier.calc x q
  succ_ne_zero : ∀ x, succ x ≠ zero
  positive : ∀ x, x ≠ zero → binary Primrec.nat_min x (succ zero) = succ zero
  identity : toCarrier.Realizes id
  constant : ∀ x, toCarrier.Realizes (fun _ => x)
  compose : ∀ a b, toCarrier.Realizes (fun i => read a (read b i))
  pointwise : ∀ {g : ℕ → ℕ}, (h : Primrec g) → ∀ a,
    toCarrier.Realizes (fun i => unary h (read a i))
  zip : ∀ {g : ℕ → ℕ → ℕ}, (h : Primrec₂ g) → ∀ a b,
    toCarrier.Realizes (fun i => binary h (read a i) (read b i))
  real_induction : ∀ f, read f zero = zero →
    (∀ i, read f i = zero → read f (succ i) = zero) → ∀ i, read f i = zero

namespace Frame

theorem arith (C : Frame) (p q : Pure) (h : ∀ x, p.val x = q.val x)
    (x : ℕ → C.Num) : C.calc x p = C.calc x q := C.fullRules rfl p q h x

variable {indexed : Bool}

/-- Existential projection on a paired numerical coordinate. This hypothesis
does not require a filter or even a distinguished functional. -/
structure Projects (C : Frame indexed) : Prop where
  projection : ∀ f : C.Real, ∃ g : C.Real, ∀ i, C.read g i = C.zero ↔
    ∃ j, C.read f (C.binary Primrec₂.natPair i j) = C.zero

structure Free (C : Frame indexed) (u : C.Functional) : Prop extends C.Projects where
  opposite : ∀ x y : C.Real, ∀ k,
    (∀ i, C.binary Primrec.nat_sub i k ≠ C.zero → (C.read x i = C.zero ↔ C.read y i ≠ C.zero)) →
      (C.answer u x = C.zero ↔ C.answer u y ≠ C.zero)

end Frame

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
