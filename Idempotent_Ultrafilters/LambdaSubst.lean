module

public import Idempotent_Ultrafilters.LambdaRename

/-! # Simultaneous capture-free substitution and its semantics -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ : Ctx} {σ τ : Ty}

abbrev Subst (Γ Δ : Ctx) := ∀ {σ : Ty}, Var Γ σ → Term Δ σ

def Subst.lift (ρ : Subst Γ Δ) : Subst (τ :: Γ) (τ :: Δ)
  | _, .zero => .var .zero
  | _, .succ v => (ρ v).wk

def Subst.single (u : Term Γ τ) : Subst (τ :: Γ) Γ
  | _, .zero => u
  | _, .succ v => .var v

def Term.subst : {Γ Δ : Ctx} → {σ : Ty} → Term Γ σ → Subst Γ Δ → Term Δ σ
  | _, _, _, .var v, ρ => ρ v
  | _, _, _, .app f x, ρ => .app (f.subst ρ) (x.subst ρ)
  | _, _, _, .lam t, ρ => .lam (t.subst (Subst.lift ρ))
  | _, _, _, .zero, _ => .zero
  | _, _, _, .succ n, ρ => .succ (n.subst ρ)
  | _, _, _, .prim h, _ => .prim h
  | _, _, _, .bin h, _ => .bin h
  | _, _, _, .recursor a f n, ρ => .recursor (a.subst ρ) (f.subst ρ) (n.subst ρ)

theorem Term.interp_subst (t : Term Γ σ) (ρ : Subst Γ Δ) (γ : ctx Γ) (δ : ctx Δ)
    (h : ∀ {υ} (v : Var Γ υ), (ρ v).interp δ = v.interp γ) :
    (t.subst ρ).interp δ = t.interp γ := by
  induction t generalizing Δ with
  | var v => exact h v
  | app f x ih jh => rw [subst,interp_app,interp_app,ih ρ γ δ h,jh ρ γ δ h]
  | lam t ih =>
    apply Ty.ext
    intro y
    rw [subst,interp_lam,interp_lam]
    apply ih
    intro υ v
    cases v with
    | zero => rfl
    | succ v => exact ((ρ v).interp_wk δ y).trans (h v)
  | zero | prim | bin => rfl
  | succ n ih => rw [subst,interp_succ,interp_succ,ih ρ γ δ h]
  | recursor a f n ih jh kh =>
    rw [subst,interp_recursor,interp_recursor,ih ρ γ δ h,jh ρ γ δ h,kh ρ γ δ h]

def Term.inst (t : Term (τ :: Γ) σ) (u : Term Γ τ) : Term Γ σ :=
  t.subst (Subst.single u)

@[simp] theorem Term.interp_inst (t : Term (τ :: Γ) σ) (u : Term Γ τ) (γ : ctx Γ) :
    (t.inst u).interp γ = t.interp (γ,u.interp γ) := by
  apply Term.interp_subst
  intro υ v
  cases v <;> rfl

theorem Term.beta (t : Term (τ :: Γ) σ) (u : Term Γ τ) :
    (t.lam.app u).interp = (t.inst u).interp :=
  Arith.Map.ext fun γ => (t.interp_inst u γ).symm

theorem Term.eta (f : Term Γ (τ ⇒ₜ σ)) :
    (Term.lam ((f.wk (τ := τ)).app (.var .zero))).interp = f.interp := by
  apply Arith.Map.ext
  intro γ
  apply Ty.ext
  intro x
  have h := congrArg (fun v : (τ ⇒ₜ σ).den => v x) (f.interp_wk γ x)
  exact h

end Idempotent_Ultrafilters.Higher.Lambda
