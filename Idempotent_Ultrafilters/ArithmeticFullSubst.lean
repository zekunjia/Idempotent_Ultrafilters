module

public import Idempotent_Ultrafilters.ArithmeticModulusSyntax

/-! # Substitution in the full function hierarchy -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Modulus

variable {Γ Δ : Ctx} {σ τ : Ty}

theorem eval_rename (t : Term Γ σ) (r : Ren Γ Δ) (γ : Env Γ) (δ : Env Δ)
    (a : ∀ {υ} (v : Var Γ υ), δ (r v) = γ v) : eval (t.rename r) δ = eval t γ := by
  induction t generalizing Δ with
  | var v => exact a v
  | lam t ih =>
    rw [Term.rename,eval,eval]
    funext z
    apply ih
    intro υ v
    cases v with
    | zero => rfl
    | succ v => exact a v
  | app _ _ ih jh => rw [Term.rename,eval,eval,ih r γ δ a,jh r γ δ a]
  | succ _ ih => rw [Term.rename,eval,eval,ih r γ δ a]
  | recursor _ _ _ ih jh kh =>
    rw [Term.rename,eval,eval,ih r γ δ a,jh r γ δ a,kh r γ δ a]
  | zero | prim | bin => rfl

theorem eval_wk (t : Term Γ σ) (γ : Env Γ) (x : Full τ) :
    eval t.wk (cons γ x) = eval t γ := eval_rename t Var.succ γ _ (fun _ => rfl)

def Attaches (r : Subst Γ Δ) (γ : Env Γ) (δ : Env Δ) : Prop :=
  ∀ {υ} (v : Var Γ υ), eval (r v) δ = γ v

variable {r : Subst Γ Δ} {γ : Env Γ} {δ : Env Δ}

theorem Attaches.lift (a : Attaches r γ δ) (z : Full τ) :
    Attaches (Subst.lift r) (cons γ z) (cons δ z) := by
  intro υ v
  cases v with
  | zero => rfl
  | succ v => exact (eval_wk (r v) δ z).trans (a v)

theorem Attaches.single (x : Term Γ σ) (γ : Env Γ) :
    Attaches (Subst.single x) (cons γ (eval x γ)) γ := by
  intro υ v
  cases v <;> rfl

theorem eval_subst (t : Term Γ σ) (a : Attaches r γ δ) :
    eval (t.subst r) δ = eval t γ := by
  induction t generalizing Δ with
  | var v => exact a v
  | lam t ih =>
    rw [Term.subst,eval,eval]
    funext z
    exact ih (a.lift z)
  | app _ _ ih jh => rw [Term.subst,eval,eval,ih a,jh a]
  | succ _ ih => rw [Term.subst,eval,eval,ih a]
  | recursor _ _ _ ih jh kh => rw [Term.subst,eval,eval,ih a,jh a,kh a]
  | zero | prim | bin => rfl

theorem holds_subst (p : Form Γ) (a : Attaches r γ δ) :
    holds (p.subst r) δ ↔ holds p γ := by
  induction p generalizing Δ with
  | eq x y => rw [Form.subst,holds,holds,eval_subst x a,eval_subst y a]
  | bot => rfl
  | imp _ _ ih jh => exact imp_congr (ih a) (jh a)
  | and _ _ ih jh => exact and_congr (ih a) (jh a)
  | all _ _ ih => exact forall_congr' fun z => ih (a.lift z)
  | ex _ _ ih => exact exists_congr fun z => ih (a.lift z)

theorem holds_inst (p : Form (τ::Γ)) (t : Term Γ τ) (e : Env Γ) :
    holds (p.inst t) e ↔ holds p (cons e (eval t e)) :=
  holds_subst p (Attaches.single t e)

theorem holds_wk (p : Form Γ) (e : Env Γ) (x : Full τ) :
    holds p.wk (cons e x) ↔ holds p e :=
  holds_subst p (r := fun v => .var v.succ) (fun _ => rfl)

theorem holds_equal (x y : Term Γ σ) (e : Env Γ) :
    holds (Equal σ x y) e ↔ eval x e = eval y e := by
  induction σ generalizing Γ with
  | N => rfl
  | arr a b _ ih =>
    rw [Equal,holds]
    refine (forall_congr' (fun z => ih _ _ (cons e z))).trans ?_
    simp only [eval,eval_wk,cons]
    exact funext_iff.symm

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Modulus
