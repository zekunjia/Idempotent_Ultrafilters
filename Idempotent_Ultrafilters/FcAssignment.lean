module

public import Idempotent_Ultrafilters.FcThread

/-! # Evaluating combinators in a tower of assignments -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.Assignment

open Filter

variable {A : Tower} {Γ Δ : Ctx} {σ : Ty}

def cons (x : Thread A σ) (e : Assignment A Γ) : Assignment A (σ :: Γ)
  | _, .here => x
  | _, .there v => e v

theorem stable_term (e : Assignment A Γ) (t : Term Γ σ) :
    ∀ᶠ n in atTop, ∀ (m : ℕ) (h : n ≤ m),
      (t.subst (e.atStage n)).subst (A.inc h).sub = t.subst (e.atStage m) := by
  filter_upwards [e.stable] with n u m h
  rw [Term.subst_subst]
  congr 1
  funext _ v
  exact u m h v

theorem stable_form (e : Assignment A Γ) (p : Form Γ) :
    ∀ᶠ n in atTop, ∀ (m : ℕ) (h : n ≤ m),
      (p.subst (e.atStage n)).subst (A.inc h).sub = p.subst (e.atStage m) := by
  filter_upwards [e.stable] with n u m h
  rw [Form.subst_subst]
  congr 1
  funext _ v
  exact u m h v

def eval (e : Assignment A Γ) (t : Term Γ σ) : Thread A σ where
  val n := t.subst (e.atStage n)
  stable := (e.stable_term t).mono fun n h => h (n+1) (Nat.le_succ n)

def pull (e : Assignment A Δ) (ρ : Sub Γ Δ) : Assignment A Γ :=
  fun v => e.eval (ρ v)

theorem inst (e : Assignment A Γ) (p : Form (σ :: Γ)) (x : Term Γ σ) (n : ℕ) :
    (p.inst x).subst (e.atStage n) = p.subst (atStage (cons (e.eval x) e) n) := by
  rw [Form.inst,Form.subst_subst]
  congr 1
  funext _ v
  cases v <;> rfl

theorem subst (e : Assignment A Δ) (ρ : Sub Γ Δ) (p : Form Γ) (n : ℕ) :
    (p.subst ρ).subst (e.atStage n) = p.subst (atStage (e.pull ρ) n) :=
  p.subst_subst ρ (e.atStage n)

end Idempotent_Ultrafilters.Higher.Fc.Henkin.Assignment
