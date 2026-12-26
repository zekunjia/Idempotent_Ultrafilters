module

public import Idempotent_Ultrafilters.LambdaTerm
public import Idempotent_Ultrafilters.ArithChoice

/-! # Formulas over finite types with numerical equality -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Arith

inductive Form : Ctx → Type where
  | eq {Γ : Ctx} (x y : Term Γ N) : Form Γ
  | bot {Γ : Ctx} : Form Γ
  | imp {Γ : Ctx} (p q : Form Γ) : Form Γ
  | and {Γ : Ctx} (p q : Form Γ) : Form Γ
  | all {Γ : Ctx} (σ : Ty) (p : Form (σ::Γ)) : Form Γ
  | ex {Γ : Ctx} (σ : Ty) (p : Form (σ::Γ)) : Form Γ

variable {Γ Δ : Ctx}

def Form.holds : {Γ : Ctx} → Form Γ → ctx Γ → Prop
  | _, .eq x y, e => x.interp e = y.interp e
  | _, .bot, _ => False
  | _, .imp p q, e => p.holds e → q.holds e
  | _, .and p q, e => p.holds e ∧ q.holds e
  | _, .all σ p, e => ∀ x : σ.den, p.holds (e,x)
  | _, .ex σ p, e => ∃ x : σ.den, p.holds (e,x)

def Form.neg (p : Form Γ) : Form Γ := .imp p .bot
def Form.or (p q : Form Γ) : Form Γ := .imp p.neg q
def Form.iff (p q : Form Γ) : Form Γ := .and (.imp p q) (.imp q p)

theorem Form.holds_neg (p : Form Γ) (e : ctx Γ) : p.neg.holds e ↔ ¬ p.holds e := Iff.rfl

theorem Form.holds_or (p q : Form Γ) (e : ctx Γ) :
    (p.or q).holds e ↔ p.holds e ∨ q.holds e := by
  change (¬ p.holds e → q.holds e) ↔ _
  tauto

theorem Form.holds_iff (p q : Form Γ) (e : ctx Γ) :
    (p.iff q).holds e ↔ (p.holds e ↔ q.holds e) :=
  iff_iff_implies_and_implies.symm

inductive Numerical : {Γ : Ctx} → Form Γ → Prop
  | eq {Γ : Ctx} (x y : Term Γ N) : Numerical (.eq x y)
  | bot {Γ : Ctx} : Numerical (.bot (Γ := Γ))
  | imp {Γ : Ctx} {p q : Form Γ} : Numerical p → Numerical q → Numerical (.imp p q)
  | and {Γ : Ctx} {p q : Form Γ} : Numerical p → Numerical q → Numerical (.and p q)
  | all {Γ : Ctx} {p : Form (N::Γ)} : Numerical p → Numerical (.all N p)
  | ex {Γ : Ctx} {p : Form (N::Γ)} : Numerical p → Numerical (.ex N p)

theorem Numerical.test {p : Form Γ} (h : Numerical p) : Test (ctx Γ) p.holds := by
  induction h with
  | eq x y => exact Test.equal x.interp y.interp
  | bot =>
    exact fun {_} _ => (A.equal (Fn.prim (Primrec.const 0)) (Fn.prim (Primrec.const 0))).neg.congr
      fun _ => by simp [Form.holds]
  | imp _ _ ih jh => exact ih.imp jh
  | and _ _ ih jh => exact ih.conj jh
  | all _ ih => exact Test.all ih
  | ex _ ih => exact Test.ex ih

end Idempotent_Ultrafilters.Higher.Lambda
