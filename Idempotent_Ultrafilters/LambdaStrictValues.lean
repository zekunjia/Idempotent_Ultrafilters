module

public import Idempotent_Ultrafilters.LambdaStrictMaps

/-! # Evaluation at all substitutions of the three-sort language -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

/-- An arrow consumes an argument at every further substitution. This
allows a numerical recursion to use two fresh variables for its step. -/
def Val : Ty → Ctx → Type
  | .N, Γ => Term Γ N
  | .arr a b, Γ => (∀ {Δ : Ctx}, Subst Γ Δ → Val a Δ) → Val b Γ

abbrev Family (σ : Ty) (Γ : Ctx) := ∀ {Δ : Ctx}, Subst Γ Δ → Val σ Δ
abbrev Store (Γ Δ : Ctx) := ∀ {σ : Ty}, Var Γ σ → Family σ Δ

def move (x : Family σ Γ) (s : Subst Γ Δ) : Family σ Δ := fun t => x (seq s t)
def pull (e : Store Γ Δ) (s : Subst Δ Θ) : Store Γ Θ := fun v => move (e v) s
def push (e : Store Γ Δ) (x : Family σ Δ) : Store (σ :: Γ) Δ
  | _, .zero => x
  | _, .succ v => e v

def Rel : (σ : Ty) → {Γ Δ : Ctx} → Subst Γ Δ → Val σ Γ → Val σ Δ → Prop
  | .N, _, _, r, x, y => Fit x ∧ Conv (Term.subst x r) y
  | .arr a b, Γ, Δ, r, f, g =>
    ∀ (x : Family a Γ) (y : Family a Δ),
      (∀ ⦃Θ Ξ : Ctx⦄ (s : Subst Γ Θ) (t : Subst Δ Ξ) (u : Subst Θ Ξ),
        Map s → Map t → Map u → Square r s t u → Rel a u (x s) (y t)) →
        Rel b r (f x) (g y)

def Along (r : Subst Γ Δ) (x : Family σ Γ) (y : Family σ Δ) :=
  ∀ ⦃Θ Ξ : Ctx⦄ (s : Subst Γ Θ) (t : Subst Δ Ξ) (u : Subst Θ Ξ),
    Map s → Map t → Map u → Square r s t u → Rel σ u (x s) (y t)

def Match (r : Subst Δ Θ) (e : Store Γ Δ) (d : Store Γ Θ) :=
  ∀ {σ : Ty} (v : Var Γ σ), Along (σ := σ) r (e v) (d v)

variable {r : Subst Γ Δ} {s : Subst Γ Θ} {t : Subst Δ Ξ} {u : Subst Θ Ξ}

theorem Along.move {x : Family σ Γ} {y : Family σ Δ} (h : Along r x y)
    (a : Map s) (b : Map t) (q : Square r s t u) : Along u (move x s) (move y t) :=
  by
    intro A B s' t' u' a' b' c' q'
    exact h (seq s s') (seq t t') u' (a.seq a') (b.seq b') c' (q.comp q')

theorem Along.here {x : Family σ Γ} {y : Family σ Δ} (h : Along r x y) (a : Map r) :
    Rel σ r (x Term.var) (y Term.var) := h _ _ _ Map.id Map.id a (Square.id r)

theorem Match.pull {e : Store Ω Γ} {d : Store Ω Δ} (h : Match r e d)
    (a : Map s) (b : Map t) (q : Square r s t u) : Match u (pull e s) (pull d t) :=
  fun v => Along.move (h v) a b q

theorem Match.push {e : Store Ω Γ} {d : Store Ω Δ} {x : Family σ Γ} {y : Family σ Δ}
    (h : Match r e d) (k : Along r x y) : Match r (push e x) (push d y) := by
  intro τ v
  cases v with
  | zero => exact k
  | succ v => exact h v

end Idempotent_Ultrafilters.Higher.Lambda.Strict
