module

public import Idempotent_Ultrafilters.LambdaFormSubst

/-! # Induction and uniform numerical choice over any finite type -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Arith

variable {Γ : Ctx} {t : Ty}

def advance : Subst (N::Γ) (N::Γ)
  | _, .zero => .succ (.var .zero)
  | _, .succ v => .var (.succ v)

def choose (t : Ty) : Subst (N :: t :: Γ) (t :: (t ⇒ₜ N) :: Γ)
  | _, .zero => .app (.var (.succ .zero)) (.var .zero)
  | _, .succ .zero => .var .zero
  | _, .succ (.succ v) => .var (.succ (.succ v))

def choice (t : Ty) (p : Form (N :: t :: Γ)) : Form Γ :=
  .imp (.all t (.ex N p)) (.ex (t ⇒ₜ N) (.all t (p.subst (choose t))))

theorem advance_iff (p : Form (N::Γ)) (e : ctx Γ) (n : ℕ) :
    (p.subst advance).holds (e,n) ↔ p.holds (e,n+1) := by
  apply Form.holds_subst
  intro υ v
  cases v <;> rfl

theorem choice_valid {p : Form (N :: t :: Γ)} (h : Numerical p) (e : ctx Γ) :
    (choice t p).holds e := by
  have hp : Test (prod (prod (ctx Γ) t.den) num) p.holds := h.test
  obtain ⟨f,hf⟩ := Test.choice hp
  intro hex
  refine ⟨f e,fun x => ?_⟩
  apply (Form.holds_subst p (choose t) ((e,x),f e x) ((e,f e),x) ?_).mpr (hf e x (hex x))
  intro υ v
  match v with
  | .zero | .succ .zero | .succ (.succ _) => rfl

def up (H : List (Form Γ)) (t : Ty) := H.map (fun p => p.wk (τ := t))

end Idempotent_Ultrafilters.Higher.Lambda
