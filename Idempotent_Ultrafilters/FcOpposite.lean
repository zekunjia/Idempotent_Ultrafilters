module

public import Idempotent_Ultrafilters.FcOppositeBase
public import Idempotent_Ultrafilters.FcFrame
public import Idempotent_Ultrafilters.NumericalOpposite

/-! # Opposite decisions on eventually complementary reals in combinator chains -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain

open Ty

section

variable {rules : ArithmeticRules} {C : Chain rules} {u : Elem C F} {x y : Elem C R}

theorem Free.intersection (h : C.Free u) (hx : apply C 1 N u x = C.zero)
    (hy : apply C 1 N u y = C.zero) : ∃ z : Elem C R, apply C 1 N u z = C.zero ∧
      ∀ i, apply C 0 N z i = C.binary Primrec.nat_max (apply C 0 N x i) (apply C 0 N y i) := by
  obtain ⟨w, rfl, hw⟩ := h
  obtain ⟨a, rfl⟩ := embed_surjective C R x
  obtain ⟨b, rfl⟩ := embed_surjective C R y
  have both := (holds_and.mp (holds_and.mp (holds_and.mp hw).2).2).1
  have d := holds_imp.mp (holds_imp.mp (holds_all.mp (holds_all.mp both a) b)
    (holds_eq.mpr hx)) (holds_eq.mpr hy)
  let e : Assignment C.tower [R,R,F] :=
    Assignment.cons b (Assignment.cons a (Assignment.cons w C.emptyAssignment))
  refine ⟨C.val e (cap (.var (.there .here)) (.var .here)), holds_eq.mp d, ?_⟩
  exact val_cap _ _

theorem Free.complement (h : C.Free u) (hx : apply C 1 N u x ≠ C.zero) :
    ∃ y : Elem C R, apply C 1 N u y = C.zero ∧
      ∀ i, apply C 0 N y i = C.unary (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)
        (apply C 0 N x i) := by
  obtain ⟨w, rfl, hw⟩ := h
  obtain ⟨a, rfl⟩ := embed_surjective C R x
  have either := holds_or.mp (holds_all.mp (holds_and.mp hw).1 a)
  have d := either.resolve_left fun t => hx (holds_eq.mp t)
  let e : Assignment C.tower [R,F] := Assignment.cons a (Assignment.cons w C.emptyAssignment)
  refine ⟨C.val e (bar (.var .here)), holds_eq.mp d, ?_⟩
  exact val_bar _

theorem Framed.tests {indexed : Bool} (d : C.Framed indexed) (h : C.Free u) :
    d.model.FilterTests u :=
  ⟨fun hx k => h.unbounded hx k, fun hx hy => h.intersection hx hy, fun hx => h.complement hx⟩

end

variable {C : Chain} {u : Elem C F}

theorem Free.tests (h : C.Free u) : C.frame.FilterTests u :=
  C.indexedFrame.tests h

/-- Even a nonstandard bound may be discarded when testing complementary sets. -/
theorem Free.opposite (h : C.Free u) (x y : Elem C R) (k : C.Num)
    (op : ∀ i, C.binary Primrec.nat_sub i k ≠ C.zero →
      (apply C 0 N x i = C.zero ↔ apply C 0 N y i ≠ C.zero)) :
    apply C 1 N u x = C.zero ↔ apply C 1 N u y ≠ C.zero :=
  h.tests.opposite x y k op

end Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain
