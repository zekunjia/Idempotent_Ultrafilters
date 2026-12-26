module

public import Idempotent_Ultrafilters.ArithmeticBaireOpen

/-! # A single three-set witness for every numerical section -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace Henkin.BaireScheme

open Chain

def insert : Subst (N::R::Γ) (N::R::R::R::R::Γ) :=
  Subst.lift (Subst.lift (fun x => .var x.succ.succ.succ))

def sound (p : Form (N::R::Γ)) : Form (R::R::R::Γ) :=
  let X : Var (N::R::R::R::R::Γ) R := .succ .zero
  let d : Term (R::R::R::Γ) R := .var .zero
  let b : Term (R::R::R::Γ) R := .var (.succ .zero)
  let a : Term (R::R::R::Γ) R := .var (.succ (.succ .zero))
  let i : Term (N::R::R::R::R::Γ) N := .var .zero
  .all R (.imp (isSet (.var .zero)) (.imp (.all N (hits X d.wk.wk i))
    (.all N (.and (.imp (hits X a.wk.wk i) (p.subst insert))
      (.imp (hits X b.wk.wk i) (p.subst insert).neg)))))

def statement (p : Form (N::R::Γ)) : Form Γ :=
  let d : Term (R::R::R::Γ) R := .var .zero
  let b : Term (R::R::R::Γ) R := .var (.succ .zero)
  let a : Term (R::R::R::Γ) R := .var (.succ (.succ .zero))
  .ex R (.ex R (.ex R ((isSet a).and ((isSet b).and ((isSet d).and
    ((upwards a).and ((upwards b).and ((upwards d).and ((dense a b).and
      ((separate a b).and ((dense d d).and (sound p))))))))))))

variable {rules : ArithmeticRules} {C : Chain rules}

noncomputable def input (e : Assignment C.tower Γ) (i : C.Num) (X : Elem C R) :
    Assignment C.tower (N::R::Γ) :=
  Assignment.cons (repr C i) (Assignment.cons (repr C X) e)

end Henkin.BaireScheme

end Idempotent_Ultrafilters.Higher.Lambda
