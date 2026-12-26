module

public import Idempotent_Ultrafilters.LambdaChoice
public import Idempotent_Ultrafilters.LambdaEquations

/-! # Extensional finite-type arithmetic with restricted and strengthened rules -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Arith

variable {Γ : Ctx} {t : Ty}

/-- Quantifier-free matrices allow parameters of any type, but
the equations in them are numerical. -/
inductive QF {Γ : Ctx} : Form Γ → Prop where
  | eq (x y : Term Γ N) : QF (.eq x y)
  | bot : QF .bot
  | imp {p q : Form Γ} : QF p → QF q → QF (.imp p q)
  | and {p q : Form Γ} : QF p → QF q → QF (.and p q)

/-- Setting `full` to false imposes the syntactic side conditions.
The full variant permits all induction formulas and numerical choice at all input types. -/
inductive Proof (full : Bool) : {Γ : Ctx} → List (Form Γ) → Form Γ → optParam ArithmeticRules .indexed → Prop where
  | hyp {rules : ArithmeticRules} {Γ H} {p : Form Γ} (h : p ∈ H) : Proof full H p rules
  | intro {rules : ArithmeticRules} {Γ H} {p q : Form Γ} : Proof full (p::H) q rules → Proof full H (.imp p q) rules
  | mp {rules : ArithmeticRules} {Γ H} {p q : Form Γ} : Proof full H (.imp p q) rules → Proof full H p rules → Proof full H q rules
  | classical {rules : ArithmeticRules} {Γ H} {p : Form Γ} : Proof full (p.neg::H) .bot rules → Proof full H p rules
  | conj {rules : ArithmeticRules} {Γ H} {p q : Form Γ} : Proof full H p rules → Proof full H q rules → Proof full H (.and p q) rules
  | left {rules : ArithmeticRules} {Γ H} {p q : Form Γ} : Proof full H (.and p q) rules → Proof full H p rules
  | right {rules : ArithmeticRules} {Γ H} {p q : Form Γ} : Proof full H (.and p q) rules → Proof full H q rules
  | gen {rules : ArithmeticRules} {Γ H t} {p : Form (t::Γ)} : Proof full (up H t) p rules → Proof full H (.all t p) rules
  | spec {rules : ArithmeticRules} {Γ H t} {p : Form (t::Γ)} (x : Term Γ t) :
      Proof full H (.all t p) rules → Proof full H (p.inst x) rules
  | witness {rules : ArithmeticRules} {Γ H t} {p : Form (t::Γ)} (x : Term Γ t) :
      Proof full H (p.inst x) rules → Proof full H (.ex t p) rules
  | obtain {rules : ArithmeticRules} {Γ H t} {q : Form Γ} {p : Form (t::Γ)} :
      Proof full H (.ex t p) rules → Proof full (p::up H t) q.wk rules → Proof full H q rules
  | refl {rules : ArithmeticRules} {Γ H t} (x : Term Γ t) : Proof full H (Equal t x x) rules
  | replace {rules : ArithmeticRules} {Γ H t} {x y : Term Γ t} (p : Form (t::Γ)) :
      Proof full H (Equal t x y) rules → Proof full H (p.inst x) rules → Proof full H (p.inst y) rules
  | defining {rules : ArithmeticRules} {Γ H t} {x y : Term Γ t} : Equation Γ x y rules → Proof full H (Equal t x y) rules
  | nonzero {rules : ArithmeticRules} {Γ H} (x : Term Γ N) : Proof full H (Form.eq x.succ .zero).neg rules
  | injective {rules : ArithmeticRules} {Γ H} (x y : Term Γ N) :
      Proof full H (.imp (.eq x.succ y.succ) (.eq x y)) rules
  | induction {rules : ArithmeticRules} {Γ H} (p : Form (N::Γ)) (h : full = true ∨ QF p) :
      Proof full H (p.inst .zero) rules →
      Proof full (p::up H N) (p.subst advance) rules → Proof full H (.all N p) rules
  | ac {rules : ArithmeticRules} {Γ H t} (p : Form (N::t::Γ)) (h : Numerical p)
      (b : full = true ∨ t = R ∧ QF p) : Proof full H (choice t p) rules

abbrev Derives {Γ : Ctx} (H : List (Form Γ)) (p : Form Γ) := Proof true H p
abbrev Proves {Γ : Ctx} (H : List (Form Γ)) (p : Form Γ) := Proof false H p

/-- Only the equations of the finite-type term constructors are available. -/
abbrev Bare {Γ : Ctx} (H : List (Form Γ)) (p : Form Γ) :=
  Proof false H p .recursion

theorem QF.numerical {p : Form Γ} (h : QF p) : Numerical p := by
  induction h with
  | eq x y => exact .eq x y
  | bot => exact .bot
  | imp _ _ ih jh => exact .imp ih jh
  | and _ _ ih jh => exact .and ih jh

end Idempotent_Ultrafilters.Higher.Lambda
