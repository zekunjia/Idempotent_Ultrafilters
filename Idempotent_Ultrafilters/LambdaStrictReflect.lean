module

public import Idempotent_Ultrafilters.LambdaStrictValues

/-! # Reading back values in the three observable types -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

def number (a : Term Γ N) : Family N Γ := fun r => a.subst r
def readN (f : Family N Γ) : Term Γ N := f Term.var
def readR (f : Family R Γ) : Term Γ R := .lam (f shift (number (.var .zero)))
def real (a : Term Γ R) : Family R Γ := fun r x => Term.app (a.subst r) (readN x)
def readF (f : Family F Γ) : Term Γ F := .lam (f shift (real (.var .zero)))
def functional (a : Term Γ F) : Family F Γ := fun r x => Term.app (a.subst r) (readR x)

variable {r : Subst Γ Δ}

structure Agrees (r : Subst Γ Δ) (x : Term Γ σ) (y : Term Δ σ) : Prop where
  source : Fit x
  eqn : Conv (x.subst r) y

namespace Agrees

theorem move {x : Term Γ σ} {y : Term Δ σ} (h : Agrees r x y)
    {s : Subst Γ Θ} {t : Subst Δ Ξ} {u : Subst Θ Ξ}
    (a : Map s) (b : Map t) (e : Square r s t u) :
    Agrees u (x.subst s) (y.subst t) :=
  ⟨h.source.subst a,by rw [e.term]; exact h.eqn.subst b⟩

theorem newest (h : Small σ) (s : Subst Γ Δ) :
    Agrees (Subst.lift s) (.var (.zero (σ := σ))) (.var .zero) :=
  ⟨.var h _,.var h _⟩

theorem number {x : Term Γ N} {y : Term Δ N} (h : Agrees r x y) :
    Along r (number x) (number y) := by
  intro Θ Ξ s t u a b _ e
  exact ⟨(h.move a b e).source,(h.move a b e).eqn⟩

end Agrees

namespace Along

theorem readN {x : Family N Γ} {y : Family N Δ} (h : Along r x y) (a : Map r) :
    Agrees r (readN x) (readN y) := ⟨(h.here a).1,(h.here a).2⟩

theorem readR {x : Family R Γ} {y : Family R Δ} (h : Along r x y) (a : Map r) :
    Agrees r (readR x) (readR y) := by
  have w := h shift shift (Subst.lift (τ := N) r) Map.shift Map.shift a.lift (Square.lift r)
    _ _ (Agrees.newest (Or.inl rfl) r).number
  exact ⟨.lam (.inl rfl) w.1,.lam (.inl rfl) w.2⟩

end Along

theorem Agrees.real {x : Term Γ R} {y : Term Δ R} (h : Agrees r x y) :
    Along r (real x) (real y) := by
  intro Θ Ξ s t u a b c e i j l
  have z := Along.readN l c
  exact ⟨.app (.inl rfl) (h.move a b e).source z.source,
    .app (.inl rfl) (h.move a b e).eqn z.eqn⟩

theorem Along.readF {x : Family F Γ} {y : Family F Δ} (h : Along r x y) (a : Map r) :
    Agrees r (readF x) (readF y) := by
  have w := h shift shift (Subst.lift (τ := R) r) Map.shift Map.shift a.lift (Square.lift r)
    _ _ (Agrees.newest (Or.inr (Or.inl rfl)) r).real
  exact ⟨.lam (.inr rfl) w.1,.lam (.inr rfl) w.2⟩

theorem Agrees.functional {x : Term Γ F} {y : Term Δ F} (h : Agrees r x y) :
    Along r (functional x) (functional y) := by
  intro Θ Ξ s t u a b c e i j l
  have z := Along.readR l c
  exact ⟨.app (.inr rfl) (h.move a b e).source z.source,
    .app (.inr rfl) (h.move a b e).eqn z.eqn⟩

end Idempotent_Ultrafilters.Higher.Lambda.Strict
