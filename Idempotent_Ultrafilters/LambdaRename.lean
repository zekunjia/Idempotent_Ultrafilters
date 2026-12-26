module

public import Idempotent_Ultrafilters.LambdaTerm

/-! # Renaming and weakening of typed terms -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ : Ctx} {σ τ : Ty}

abbrev Ren (Γ Δ : Ctx) := ∀ {σ : Ty}, Var Γ σ → Var Δ σ

def Ren.lift (ρ : Ren Γ Δ) : Ren (τ :: Γ) (τ :: Δ)
  | _, .zero => .zero
  | _, .succ v => .succ (ρ v)

def Term.rename : {Γ Δ : Ctx} → {σ : Ty} → Term Γ σ → Ren Γ Δ → Term Δ σ
  | _, _, _, .var v, ρ => .var (ρ v)
  | _, _, _, .app f x, ρ => .app (f.rename ρ) (x.rename ρ)
  | _, _, _, .lam t, ρ => .lam (t.rename (Ren.lift ρ))
  | _, _, _, .zero, _ => .zero
  | _, _, _, .succ n, ρ => .succ (n.rename ρ)
  | _, _, _, .prim h, _ => .prim h
  | _, _, _, .bin h, _ => .bin h
  | _, _, _, .recursor a f n, ρ => .recursor (a.rename ρ) (f.rename ρ) (n.rename ρ)

def Term.wk (t : Term Γ σ) : Term (τ :: Γ) σ := t.rename Var.succ

theorem Term.interp_rename (t : Term Γ σ) (ρ : Ren Γ Δ) (γ : ctx Γ) (δ : ctx Δ)
    (h : ∀ {υ} (v : Var Γ υ), (ρ v).interp δ = v.interp γ) :
    (t.rename ρ).interp δ = t.interp γ := by
  induction t generalizing Δ with
  | var v => exact h v
  | app f x ih jh => rw [rename,interp_app,interp_app,ih ρ γ δ h,jh ρ γ δ h]
  | lam t ih =>
    apply Ty.ext
    intro y
    rw [rename,interp_lam,interp_lam]
    apply ih
    intro υ v
    cases v with
    | zero => rfl
    | succ v => exact h v
  | zero | prim | bin => rfl
  | succ n ih => rw [rename,interp_succ,interp_succ,ih ρ γ δ h]
  | recursor a f n ih jh kh =>
    rw [rename,interp_recursor,interp_recursor,ih ρ γ δ h,jh ρ γ δ h,kh ρ γ δ h]

@[simp] theorem Term.interp_wk (t : Term Γ σ) (γ : ctx Γ) (y : τ.den) :
    (t.wk (τ := τ)).interp (γ,y) = t.interp γ :=
  t.interp_rename Var.succ γ (γ,y) (fun _ => rfl)

end Idempotent_Ultrafilters.Higher.Lambda
