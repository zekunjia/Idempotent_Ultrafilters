module

public import Idempotent_Ultrafilters.LambdaStrictLogicContext

/-! # Transferring derivations through a formula and term translation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

/-- The logical clauses operate on syntax; substitution across a binder
and the extensionality and comprehension patterns need only conversion. -/
structure Translation where
  form : ∀ {Γ : Ctx}, Form Γ → Form Γ
  term : ∀ {Γ : Ctx} {σ : Ty}, Term Γ σ → Term Γ σ
  fit : ∀ {Γ : Ctx} {σ : Ty} {x : Term Γ σ}, Small σ → Fit (term x)
  legal : ∀ {Γ : Ctx} (p : Form Γ), Legal (form p)
  qf : ∀ {Γ : Ctx} {p : Form Γ}, QF p → QF (form p)
  bot : ∀ {Γ : Ctx}, form (Γ := Γ) .bot = .bot
  imp : ∀ {Γ : Ctx} (p q : Form Γ), form (.imp p q) = .imp (form p) (form q)
  and : ∀ {Γ : Ctx} (p q : Form Γ), form (.and p q) = .and (form p) (form q)
  all : ∀ {Γ : Ctx} {σ : Ty}, Small σ → ∀ p : Form (σ::Γ), form (.all σ p) = .all σ (form p)
  ex : ∀ {Γ : Ctx} {σ : Ty}, Small σ → ∀ p : Form (σ::Γ), form (.ex σ p) = .ex σ (form p)
  eq : ∀ {Γ : Ctx} (x y : Term Γ N), form (.eq x y) = .eq (term x) (term y)
  zero : ∀ {Γ : Ctx}, term (Γ := Γ) .zero = .zero
  succ : ∀ {Γ : Ctx} (x : Term Γ N), term x.succ = (term x).succ
  wk : ∀ {Γ : Ctx} {σ : Ty}, Small σ → ∀ p : Form Γ,
    EqForm (form (p.wk (τ := σ))) (form p).wk
  inst : ∀ {Γ : Ctx} {σ : Ty}, Small σ → ∀ (p : Form (σ::Γ)) (x : Term Γ σ),
    EqForm (form (p.inst x)) ((form p).inst (term x))
  advance : ∀ {Γ : Ctx} (p : Form (N::Γ)),
    EqForm (form (p.subst Lambda.advance)) ((form p).subst Lambda.advance)
  choice : ∀ {Γ : Ctx} (p : Form (N::R::Γ)),
    EqForm (form (Lambda.choice R p)) (Lambda.choice R (form p))
  equal : ∀ {Γ : Ctx} {σ : Ty}, Small σ → ∀ x y : Term Γ σ,
    EqForm (form (Equal σ x y)) (Equal σ (term x) (term y))
  defining : ∀ {Γ : Ctx} {σ : Ty} {x y : Term Γ σ} (q : Term (σ::Γ) N),
    Equation Γ x y .recursion → Conv (term (q.inst x)) (term (q.inst y))

end Idempotent_Ultrafilters.Higher.Lambda.Strict
