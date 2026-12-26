module

public import Idempotent_Ultrafilters.LambdaPolynomials
public import Idempotent_Ultrafilters.LambdaPureLift
public import Idempotent_Ultrafilters.LambdaSearchLimit
public import Idempotent_Ultrafilters.LambdaCoreCompare
public import Idempotent_Ultrafilters.LambdaCoreDetect

/-! # Uniform abstraction over the recursion-only number domain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

namespace Chain

variable (C)

def point : (σ : Ty) → Elem C σ
  | .N => C.zero
  | .arr a b => apply C (C.k b a) (point b)

/-- Abstraction chooses the unique representative on internal maps only.
No evaluation rule is asserted for external maps. -/
def tab (f : Elem C σ → Elem C τ) : Elem C (σ ⇒ₜ τ) := by
  classical
  exact if h : ∃ y : Elem C (σ ⇒ₜ τ), ∀ x, apply C y x = f x then h.choose
    else C.point _

variable {C}

theorem tab_eq {f : Elem C σ → Elem C τ} (y : Elem C (σ ⇒ₜ τ))
    (h : ∀ x, apply C y x = f x) : C.tab f = y := by
  unfold tab
  have e : ∃ y : Elem C (σ ⇒ₜ τ), ∀ x, apply C y x = f x := ⟨y,h⟩
  rw [dite_eq_left e]
  exact Chain.funext fun x => (e.choose_spec x).trans (h x).symm

end Chain

namespace Poly

variable {f : Args C Γ → Elem C σ → Elem C τ}

/-- Abstraction commutes with simultaneous variation of all parameters. -/
theorem tab (h : Poly C (σ :: Γ) fun v => f v.1 v.2) :
    Poly C Γ fun v => C.tab (f v) := by
  obtain ⟨g,hg,e⟩ := h.curry
  exact hg.congr fun v => (Chain.tab_eq (g v) (e v)).symm

theorem tab_eval (h : Poly C (σ :: Γ) fun v => f v.1 v.2)
    (a : Args C Γ) (x : Elem C σ) : apply C (C.tab (f a)) x = f a x := by
  obtain ⟨g,_,e⟩ := h.curry
  rw [Chain.tab_eq (g a) (e a),e]

theorem eval {u : Elem C σ → Elem C τ} (h : Poly C [σ] fun v => u v.2)
    (x : Elem C σ) : apply C (C.tab u) x = u x :=
  tab_eval (f := fun _ => u) h () x

theorem succ {x : Args C Γ → C.Num} (hx : Poly C Γ x) :
    Poly C Γ fun v => C.succ (x v) := (Poly.const C.suc).app hx

end Poly

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
