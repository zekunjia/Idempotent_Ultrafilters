module

public import Idempotent_Ultrafilters.LambdaSubst
public import Idempotent_Ultrafilters.LambdaForm

/-! # Substitution of terms in formulas and extensional equality -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ : Ctx} {τ : Ty}

def Form.subst : {Γ Δ : Ctx} → Form Γ → Subst Γ Δ → Form Δ
  | _, _, .eq x y, ρ => .eq (x.subst ρ) (y.subst ρ)
  | _, _, .bot, _ => .bot
  | _, _, .imp p q, ρ => .imp (p.subst ρ) (q.subst ρ)
  | _, _, .and p q, ρ => .and (p.subst ρ) (q.subst ρ)
  | _, _, .all σ p, ρ => .all σ (p.subst (Subst.lift ρ))
  | _, _, .ex σ p, ρ => .ex σ (p.subst (Subst.lift ρ))

theorem Form.holds_subst (p : Form Γ) (ρ : Subst Γ Δ) (γ : ctx Γ) (δ : ctx Δ)
    (h : ∀ {υ} (v : Var Γ υ), (ρ v).interp δ = v.interp γ) :
    (p.subst ρ).holds δ ↔ p.holds γ := by
  induction p generalizing Δ with
  | eq x y => rw [subst,holds,holds,x.interp_subst ρ γ δ h,y.interp_subst ρ γ δ h]
  | bot => rfl
  | imp p q ih jh => exact imp_congr (ih ρ γ δ h) (jh ρ γ δ h)
  | and p q ih jh => exact and_congr (ih ρ γ δ h) (jh ρ γ δ h)
  | all σ p ih =>
    rw [subst,holds,holds]
    apply forall_congr'
    intro y
    apply ih
    intro υ v
    cases v with
    | zero => rfl
    | succ v => exact ((ρ v).interp_wk δ y).trans (h v)
  | ex σ p ih =>
    rw [subst,holds,holds]
    apply exists_congr
    intro y
    apply ih
    intro υ v
    cases v with
    | zero => rfl
    | succ v => exact ((ρ v).interp_wk δ y).trans (h v)

def Form.wk (p : Form Γ) : Form (τ :: Γ) := p.subst (fun v => .var (.succ v))

@[simp] theorem Form.holds_wk (p : Form Γ) (e : ctx Γ) (x : τ.den) :
    (p.wk (τ := τ)).holds (e,x) ↔ p.holds e :=
  p.holds_subst (fun v => .var (.succ v)) e (e,x) (fun _ => rfl)

def Form.inst (p : Form (τ :: Γ)) (t : Term Γ τ) : Form Γ := p.subst (Subst.single t)

@[simp] theorem Form.holds_inst (p : Form (τ :: Γ)) (t : Term Γ τ) (e : ctx Γ) :
    (p.inst t).holds e ↔ p.holds (e,t.interp e) := by
  apply Form.holds_subst
  intro υ v
  cases v <;> rfl

theorem Numerical.subst {p : Form Γ} (hp : Numerical p) (ρ : Subst Γ Δ) :
    Numerical (p.subst ρ) := by
  induction hp generalizing Δ with
  | eq => exact .eq _ _
  | bot => exact .bot
  | imp _ _ ih jh => exact .imp (ih ρ) (jh ρ)
  | and _ _ ih jh => exact .and (ih ρ) (jh ρ)
  | all _ ih => exact .all (ih (Subst.lift ρ))
  | ex _ ih => exact .ex (ih (Subst.lift ρ))

def Equal : {Γ : Ctx} → (σ : Ty) → Term Γ σ → Term Γ σ → Form Γ
  | _, N, s, t => .eq s t
  | _, arr σ τ, s, t => .all σ (Equal τ (s.wk.app (.var .zero)) (t.wk.app (.var .zero)))

@[simp] theorem holds_equal (σ : Ty) (s t : Term Γ σ) (e : ctx Γ) :
    (Equal σ s t).holds e ↔ s.interp e = t.interp e := by
  induction σ generalizing Γ with
  | N => rfl
  | arr σ τ _ ih =>
    have app (f : Term Γ (σ ⇒ₜ τ)) (x : σ.den) :
        ((f.wk (τ := σ)).app (.var .zero)).interp (e,x) = f.interp e x := by
      have h := congrArg (fun g : (σ ⇒ₜ τ).den => g x) (f.interp_wk e x)
      exact h
    rw [Equal,Form.holds]
    have step (x : σ.den) := ih (Γ := σ :: Γ)
      (s.wk.app (.var .zero)) (t.wk.app (.var .zero)) (e,x)
    constructor
    · intro h
      apply Ty.ext
      intro x
      exact (app s x).symm.trans (((step x).mp (h x)).trans (app t x))
    · intro eq x
      apply (step x).mpr
      have e' := congrArg (fun g : (σ ⇒ₜ τ).den => g x) eq
      exact (app s x).trans (e'.trans (app t x).symm)

end Idempotent_Ultrafilters.Higher.Lambda
