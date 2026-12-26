module

public import Idempotent_Ultrafilters.NumericalZeros

/-!
# Eventual complementation on numerical frames

Three consequences of the free-ultrafilter clauses suffice; neither a
choice principle nor existential projection is used.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

structure FilterTests (C : Frame indexed) (u : C.Functional) : Prop where
  unbounded : ∀ {x}, C.answer u x = C.zero → ∀ k, ∃ i,
    C.binary Primrec.nat_sub i k ≠ C.zero ∧ C.read x i = C.zero
  intersection : ∀ {x y}, C.answer u x = C.zero → C.answer u y = C.zero →
    ∃ z, C.answer u z = C.zero ∧ ∀ i,
      C.read z i = C.binary Primrec.nat_max (C.read x i) (C.read y i)
  complement : ∀ {x}, C.answer u x ≠ C.zero →
    ∃ y, C.answer u y = C.zero ∧ ∀ i,
      C.read y i = C.unary (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id) (C.read x i)

variable {C : Frame indexed} {u : C.Functional} {x y : C.Real}

theorem FilterTests.joint (h : C.FilterTests u) (hx : C.answer u x = C.zero)
    (hy : C.answer u y = C.zero) (k : C.Num) :
    ∃ i, C.binary Primrec.nat_sub i k ≠ C.zero ∧
      C.read x i = C.zero ∧ C.read y i = C.zero := by
  obtain ⟨z, hz, val⟩ := h.intersection hx hy
  obtain ⟨i, lt, eq⟩ := h.unbounded hz k
  rw [val, C.max_zero] at eq
  exact ⟨i, lt, eq⟩

/-- Agreement with the complement above a (possibly nonstandard) bound
forces opposite decisions. -/
theorem FilterTests.opposite (h : C.FilterTests u) (x y : C.Real) (k : C.Num)
    (op : ∀ i, C.binary Primrec.nat_sub i k ≠ C.zero →
      (C.read x i = C.zero ↔ C.read y i ≠ C.zero)) :
    C.answer u x = C.zero ↔ C.answer u y ≠ C.zero := by
  constructor
  · intro hx hy
    obtain ⟨i, lt, hi, hj⟩ := h.joint hx hy k
    exact (op i lt).mp hi hj
  · intro hy
    by_contra hx
    obtain ⟨a, ha, valA⟩ := h.complement hx
    obtain ⟨b, hb, valB⟩ := h.complement hy
    obtain ⟨i, lt, hi, hj⟩ := h.joint ha hb k
    rw [valA, C.bar_zero] at hi
    rw [valB, C.bar_zero] at hj
    exact hi ((op i lt).mpr hj)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
