module

public import Idempotent_Ultrafilters.LambdaCoreFree

/-! # Pointwise maximum by iterating predecessor -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace CoreSearch

open Search Term

variable {H : List (Form Γ)} {a b : Term Γ N} {u m : Var Γ F} {p q : Form Γ}

def previous (x : Term Γ N) : Term Γ N :=
  .recursor .zero (.lam (.lam (.var (.succ .zero)))) x

def decrease : Term Γ (N ⇒ₜ R) :=
  .lam (.lam (previous (.var .zero)))

def largest (x y : Term Γ N) := add x (.recursor y decrease x)

def intersection (x y : Term Γ R) : Term Γ R :=
  .lam (largest (x.wk.app (.var .zero)) (y.wk.app (.var .zero)))

theorem decrease_interp (γ : ctx Γ) (i x : ℕ) :
    (decrease (Γ := Γ)).interp γ i x = x - 1 := by
  cases x <;> rfl

theorem largest_interp (x y : Term Γ N) (γ : ctx Γ) :
    (largest x y).interp γ = Nat.max (x.interp γ) (y.interp γ) := by
  rw [largest,add_interp,interp_recursor]
  have e (i : ℕ) :
      Nat.rec (motive := fun _ => ℕ) (y.interp γ)
        (fun j k => (decrease (Γ := Γ)).interp γ j k) i = Nat.sub (y.interp γ) i := by
    induction i with
    | zero => rfl
    | succ n ih =>
      simp only [decrease_interp] at ih ⊢
      exact (congrArg (fun m : ℕ => m - 1) ih).trans
        ((show ∀ a b : ℕ, a - b - 1 = a - (b+1) by intros; omega) _ _)
  exact (congrArg (Nat.add (x.interp γ)) (e (x.interp γ))).trans
    ((show ∀ i j : ℕ, i + (j-i) = max i j by intros; omega) _ _)

theorem intersection_interp (x y : Term Γ R) (γ : ctx Γ) :
    (intersection x y).interp γ = (cap x y).interp γ := by
  rw [cap_interp]
  apply Ty.ext
  intro n
  refine (largest_interp (x.wk.app (.var .zero)) (y.wk.app (.var .zero)) (γ,n)).trans ?_
  exact congrArg₂ (fun a b : R.den => Nat.max (a n) (b n))
    (x.interp_wk (τ := N) γ n) (y.interp_wk (τ := N) γ n)

end CoreSearch

end Idempotent_Ultrafilters.Higher.Lambda
