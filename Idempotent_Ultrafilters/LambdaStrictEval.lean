module

public import Idempotent_Ultrafilters.LambdaStrictReflect

/-! # Reducing higher-type abbreviations inside numerical expressions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

def steps (f : Family (N ⇒ₜ R) Γ) : Term (N::N::Γ) N :=
  f (seq shift shift) (number (.var (.succ .zero))) (number (.var .zero))

theorem Along.steps {r : Subst Γ Δ} {x : Family (N ⇒ₜ R) Γ} {y : Family (N ⇒ₜ R) Δ}
    (h : Along r x y) (a : Map r) : Agrees (Subst.lift (Subst.lift r)) (steps x) (steps y) := by
  have d : Agrees (Subst.lift (Subst.lift r))
      (.var (.succ (.zero (σ := N)))) (.var (.succ .zero)) (Γ := N::N::Γ) (Δ := N::N::Δ) :=
    ⟨.var (.inl rfl) _,.var (.inl rfl) _⟩
  have w := h (seq shift shift) (seq shift shift) _ (Map.shift.seq Map.shift)
    (Map.shift.seq Map.shift) (Map.lift a.lift) ((Square.lift r).comp (Square.lift _))
    _ _ d.number _ _ (Agrees.newest (Or.inl rfl) (Subst.lift r)).number
  exact ⟨w.1,w.2⟩

/-- Uninterpreted numerical constants are sent to constant zero. Their
defining equations are absent from the source calculus. -/
def eval : {Γ Δ : Ctx} → {σ : Ty} → Term Γ σ → Store Γ Δ → Val σ Δ
  | _, _, _, .var v, e => e v Term.var
  | _, _, _, .app f x, e => eval f e (fun r => eval x (pull e r))
  | _, _, _, .lam b, e => fun x => eval b (push e x)
  | _, _, _, .zero, _ => Term.zero
  | _, _, _, .succ x, e => Term.succ (eval x e)
  | _, _, _, .prim _, _ => fun _ => Term.zero
  | _, _, _, .bin _, _ => fun _ _ => Term.zero
  | _, _, _, .recursor a b n, e =>
    loop (eval a e) (steps fun r => eval b (pull e r)) (eval n e)

def run (x : Term Γ σ) (e : Store Γ Δ) : Family σ Δ := fun r => eval x (pull e r)

variable {r : Subst Δ Θ} {e : Store Γ Δ} {d : Store Γ Θ}

theorem Match.eval (h : Match r e d) (a : Map r) (x : Term Γ σ) :
    Rel σ r (eval x e) (eval x d) := by
  induction x generalizing Δ Θ with
  | var v => exact (h v).here a
  | zero => exact ⟨.zero,.zero⟩
  | succ _ ih => exact ⟨.succ (ih h a).1,.succ (ih h a).2⟩
  | prim => exact fun _ _ _ => ⟨.zero,.zero⟩
  | bin => exact fun _ _ _ _ _ _ => ⟨.zero,.zero⟩
  | app f x ih jh =>
    refine ih h a (run x e) (run x d) ?_
    intro A B s t u b c m q
    exact jh (h.pull b c q) m
  | lam _ ih =>
    intro x y l
    exact ih (h.push l) a
  | recursor i f n ih jh kh =>
    have l : Along r (run f e) (run f d) := by
      intro A B s t u b c m q
      exact jh (h.pull b c q) m
    exact ⟨.recur (ih h a).1 (l.steps a).source (kh h a).1,
      .recur (ih h a).2 (l.steps a).eqn (kh h a).2⟩

theorem Match.run (h : Match r e d) (x : Term Γ σ) : Along r (run x e) (run x d) := by
  intro A B s t u b c m q
  exact Match.eval (h.pull b c q) m x

end Idempotent_Ultrafilters.Higher.Lambda.Strict
