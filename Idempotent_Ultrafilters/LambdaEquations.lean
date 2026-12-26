module

public import Idempotent_Ultrafilters.LambdaPrimComplete

/-! # Typed equations and substitution instances of numerical laws -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ : Ctx} {t : Ty}

/-- In the recursion-only system, indexed symbols, if present, have no
defining equations. They may be eliminated by replacing them with closed terms. -/
inductive ArithmeticRules where
  | recursion
  | indexed

inductive Equation (Γ : Ctx) : {t : Ty} → Term Γ t → Term Γ t → optParam ArithmeticRules .indexed → Prop where
  | arithmetic (p q : Pure) (h : PrimEquation p q) (s : ℕ → Term Γ N) :
      Equation Γ (p.fill s) (q.fill s)
  | recZero {rules : ArithmeticRules} (a : Term Γ N) (f : Term Γ (N ⇒ₜ R)) :
      Equation Γ (.recursor a f .zero) a rules
  | recStep {rules : ArithmeticRules} (a : Term Γ N) (f : Term Γ (N ⇒ₜ R)) (n : Term Γ N) :
      Equation Γ (.recursor a f n.succ) ((f.app n).app (.recursor a f n)) rules
  | beta {rules : ArithmeticRules} {σ τ : Ty} (b : Term (σ :: Γ) τ) (x : Term Γ σ) :
      Equation Γ (b.lam.app x) (b.inst x) rules
  | eta {rules : ArithmeticRules} {σ τ : Ty} (f : Term Γ (σ ⇒ₜ τ)) :
      Equation Γ (.lam ((f.wk (τ := σ)).app (.var .zero))) f rules
  | K {rules : ArithmeticRules} {σ τ : Ty} (x : Term Γ σ) (y : Term Γ τ) :
      Equation Γ (((Term.K σ τ).app x).app y) x rules
  | S {rules : ArithmeticRules} {σ τ υ : Ty} (f : Term Γ (σ ⇒ₜ τ ⇒ₜ υ)) (g : Term Γ (σ ⇒ₜ τ)) (x : Term Γ σ) :
      Equation Γ ((((Term.S σ τ υ).app f).app g).app x) ((f.app x).app (g.app x)) rules

theorem PrimEquation.fill {p q : Pure} {Γ : Ctx} (hp : PrimEquation p q) (σ : ℕ → Term Γ N) :
    Equation Γ (p.fill σ) (q.fill σ) :=
  .arithmetic p q hp σ

theorem Equation.allow {rules : ArithmeticRules} {x y : Term Γ t} (h : Equation Γ x y rules) :
    Equation Γ x y := by
  cases h <;> constructor
  assumption

theorem Equation.sound {rules : ArithmeticRules} {x y : Term Γ t} (h : Equation Γ x y rules) (e : ctx Γ) :
    x.interp e = y.interp e := by
  cases h with
  | arithmetic p q h s => exact (p.eval s e).trans ((h.sound _).trans (q.eval s e).symm)
  | recZero | recStep | K | S => rfl
  | beta b x => exact (b.interp_inst x e).symm
  | eta f => exact congrArg (fun g => Arith.Map.act g e) f.eta

end Idempotent_Ultrafilters.Higher.Lambda
