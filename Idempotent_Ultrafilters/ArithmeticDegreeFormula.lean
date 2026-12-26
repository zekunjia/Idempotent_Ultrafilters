module

public import Idempotent_Ultrafilters.ArithmeticDegreeOpen

/-! # Degree-two syntax of a common dense family and two open decisions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace BaireScheme

open Chain
open Lambda.Henkin (Frame)

def insert : Sub (N::R::Γ) (N::R::R::R::R::Γ) :=
  lift (lift (fun x => .var x.there.there.there))

def sound (p : Form (N::R::Γ)) : Form (R::R::R::Γ) :=
  let X : Term (N::R::R::R::R::Γ) R := .var (.there .here)
  let d : Term (R::R::R::Γ) R := .var .here
  let b : Term (R::R::R::Γ) R := .var (.there .here)
  let a : Term (R::R::R::Γ) R := .var (.there (.there .here))
  let i : Term (N::R::R::R::R::Γ) N := .var .here
  .all R (.imp (bit (.var .here)) (.imp (.all N (hits X d.wk.wk i))
    (.all N (.and (.imp (hits X a.wk.wk i) (p.subst insert))
      (.imp (hits X b.wk.wk i) (p.subst insert).neg)))))

def statement (p : Form (N::R::Γ)) : Form Γ :=
  let d : Term (R::R::R::Γ) R := .var .here
  let b : Term (R::R::R::Γ) R := .var (.there .here)
  let a : Term (R::R::R::Γ) R := .var (.there (.there .here))
  .ex R (.ex R (.ex R ((bit a).and ((bit b).and ((bit d).and
    ((upwards a).and ((upwards b).and ((upwards d).and ((dense a b).and
      ((separate a b).and ((dense d d).and (sound p))))))))))))


variable {rules : ArithmeticRules} {C : Chain rules} {idx : Bool}
  (v : C.Framed idx) (e : Assignment C.tower Γ)

theorem holds_insert (a b d x : Thread C.tower R) (i : Thread C.tower N)
    (p : Form (N::R::Γ)) :
    C.Holds (Assignment.cons i (Assignment.cons x (Assignment.cons d
      (Assignment.cons b (Assignment.cons a e))))) (p.subst insert) ↔
      C.Holds (Assignment.cons i (Assignment.cons x e)) p := by
  rw [holds_subst]
  apply Iff.of_eq
  apply congrArg (fun w : Assignment C.tower (N::R::Γ) => C.Holds w p)
  funext σ z
  cases z with
  | here => rfl
  | there y => cases y <;> rfl

end BaireScheme

end Idempotent_Ultrafilters.Higher.Fc.Henkin
