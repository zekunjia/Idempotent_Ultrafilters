module

public import Idempotent_Ultrafilters.LambdaCombinators

/-! # Internal operations with arbitrary parameters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {rules : ArithmeticRules}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {C : Chain rules} {υ : Ty}

/-- Finite tuples, newest coordinate on the right. -/
def Args (C : Chain rules) : Ctx → Type
  | [] => Unit
  | σ::Γ => Args C Γ × Elem C σ

def coord (C : Chain rules) : {Γ : Ctx} → {σ : Ty} → Var Γ σ → Args C Γ → Elem C σ
  | _, _, .zero, x => x.2
  | _, _, .succ v, x => coord C v x.1

/-- Closure of the projections and parameters under application.
No arbitrary function between quotient domains is made internal. -/
inductive Poly (C : Chain rules) (Γ : Ctx) :
    {σ : Ty} → (Args C Γ → Elem C σ) → Prop where
  | var {σ : Ty} (v : Var Γ σ) : Poly C Γ (coord C v)
  | const {σ : Ty} (x : Elem C σ) : Poly C Γ (fun _ => x)
  | app {σ τ : Ty} {f : Args C Γ → Elem C (σ ⇒ₜ τ)} {x : Args C Γ → Elem C σ} :
      Poly C Γ f → Poly C Γ x → Poly C Γ (fun e => apply C (f e) (x e))

namespace Poly

variable {x y : Args C Γ → Elem C σ}

theorem congr (d : Poly C Γ x) (e : ∀ a, x a = y a) : Poly C Γ y := funext e ▸ d

theorem pre (d : Poly C Γ x) (r : Args C Δ → Args C Γ)
    (h : ∀ {t} (v : Var Γ t), Poly C Δ (fun e => coord C v (r e))) :
    Poly C Δ fun e => x (r e) := by
  induction d with
  | var v => exact h v
  | const a => exact .const a
  | app _ _ ih jh => exact ih.app jh

theorem wk (d : Poly C Γ x) : Poly C (τ::Γ) fun e => x e.1 :=
  d.pre (Δ := τ::Γ) (fun e => e.1) (fun v => .var v.succ)

theorem last : Poly C (σ::Γ) fun e => (e.2 : Elem C σ) := .var .zero

theorem curry {x : Args C (σ::Γ) → Elem C τ} (d : Poly C (σ::Γ) x) :
    ∃ g : Args C Γ → Elem C (σ ⇒ₜ τ), Poly C Γ g ∧
      ∀ a b, apply C (g a) b = x (a,b) := by
  induction d with
  | var v =>
    cases v with
    | zero => exact ⟨_,.const (C.ident _),fun _ _ => C.ident_app _⟩
    | succ v => exact ⟨_,(Poly.const (Γ := Γ) (C.k _ σ)).app (.var v),fun _ _ => C.k_app _ _⟩
  | const x => exact ⟨_,(Poly.const (Γ := Γ) (C.k _ σ)).app (.const x),fun _ _ => C.k_app _ _⟩
  | app _ _ ih jh =>
    obtain ⟨f,hf,ef⟩ := ih
    obtain ⟨g,hg,eg⟩ := jh
    refine ⟨_,((Poly.const (C.s _ _ _)).app hf).app hg,fun a b => ?_⟩
    rw [C.s_app,ef,eg]

end Poly

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
