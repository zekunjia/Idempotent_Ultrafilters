module

public import Idempotent_Ultrafilters.LambdaChangeBase
public import Idempotent_Ultrafilters.LambdaOpApprox

/-! # Primitive recursive translations of joint oracle addresses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool} {C : Frame indexed} {Γ Δ Θ : Ctx} {σ τ : Ty}

variable (C)

theorem mixed_numeric (B X : C.Real) :
    Numeric C [N] fun e => C.mixed B X e.2 :=
  (C.joined_numeric B X).sub_one (P := C.joined B X) (Poly.last.unary mixPr)

theorem mixed_approx (B : C.Real) : C.Approx fun n X => C.mixed B X n :=
  (C.joined_approx B).reindex (f := C.unary mixPr) (Poly.last.unary mixPr)

variable (C : Frame)

@[simp] theorem mixed_even (B X : C.Real) (n : C.Num) :
    C.mixed B X (C.binary Primrec.nat_add n n) ↔ C.read B n = C.zero := by
  have v := Computes.var C (fun _ => n) 0
  have e : C.unary mixPr (C.binary Primrec.nat_add n n) = C.pair C.zero n := by
    apply (((v.binary v Primrec.nat_add).unary mixPr).eq
      ((Computes.zero C _).binary v Primrec₂.natPair)).valid
    intro x
    exact congrArg₂ Nat.pair (by omega) (by omega)
  simp [mixed, e, joined]

def oddTest : FiniteTest :=
  let t := Pure.var 0
  .eq (.prim mixPr (.succ (.bin Primrec.nat_add t t))) (.pair (.succ .zero) t)

class Odd (C : Frame indexed) : Prop where
  law : indexed = false → FiniteTest.Valid C.toCarrier oddTest

instance (C : Frame) : C.Odd where
  law := by simp

theorem odd_address (C : Frame indexed) [o : C.Odd] (n : C.Num) :
    C.unary mixPr (C.succ (C.binary Primrec.nat_add n n)) = C.pair (C.succ C.zero) n := by
  cases indexed with
  | false => exact o.law rfl n C.zero C.zero C.zero
  | true =>
    have v := Computes.var C (fun _ => n) 0
    apply (((v.binary v Primrec.nat_add).succ.unary mixPr).eq
      ((Computes.zero C _).succ.binary v Primrec₂.natPair)).valid
    intro x
    exact congrArg₂ Nat.pair (by omega) (by omega)

@[simp] theorem mixed_odd (C : Frame indexed) [C.Odd] (B X : C.Real) (n : C.Num) :
    C.mixed B X (C.succ (C.binary Primrec.nat_add n n)) ↔ C.read X n = C.zero := by
  simp [mixed, C.odd_address, joined, C.succ_ne_zero]

private theorem foldPr : Primrec (fun z : ℕ =>
    let n := z.unpair.2 + z.unpair.2
    if z.unpair.1 = 0 then n else n.succ) := by
  have j := Primrec.snd.comp Primrec.unpair
  have n := Primrec.nat_add.comp j j
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
    n (Primrec.succ.comp n)

private theorem mixed_fold (B X : C.Real) (n : C.Num) :
    C.mixed B X (C.unary foldPr n) ↔ C.joined B X n := by
  have v := Computes.var C (fun _ => n) 0
  have t := (v.unary (Primrec.fst.comp Primrec.unpair)).eq (Computes.zero C _)
  have j := v.unary (Primrec.snd.comp Primrec.unpair)
  have z := j.binary j Primrec.nat_add
  by_cases e : C.left n = C.zero
  · have f : C.unary foldPr n = C.binary Primrec.nat_add (C.right n) (C.right n) :=
      (t.imp ((v.unary foldPr).eq z)).valid (fun _ hx => ite_eq_left hx) e
    rw [f, mixed_even]
    simp [joined, e]
  · have f : C.unary foldPr n = C.succ (C.binary Primrec.nat_add (C.right n) (C.right n)) :=
      (t.neg.imp ((v.unary foldPr).eq z.succ)).valid (fun _ hx => ite_eq_right hx) e
    rw [f, mixed_odd]
    simp [joined, e]

theorem Ranked.reindex {C : Frame} {A D : C.Num → Prop} {t : C.Real}
    (ht : C.Ranked A t) (hu : C.Projects) {f : C.Num → C.Num}
    (d : C.DefFn f) (e : ∀ n, A (f n) ↔ D n) : ∃ v, C.Ranked D v := by
  obtain ⟨q, hq⟩ := d.comp (DefFn.right C)
  apply ht.change hu (.ex (.conj q (.probe (.right .arg))))
  intro z
  simp [run, hq, e]

theorem has_mixed (hu : C.Projects) (B X : C.Real) :
    (∃ t, C.Ranked (C.joined B X) t) ↔ ∃ t, C.Ranked (C.mixed B X) t := by
  constructor
  · rintro ⟨t, ht⟩
    exact ht.reindex hu (DefFn.primrec C mixPr) (fun _ => Iff.rfl)
  · rintro ⟨t, ht⟩
    exact ht.reindex hu (DefFn.primrec C foldPr) (C.mixed_fold B X)



end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
