module

public import Idempotent_Ultrafilters.ArithmeticModulusSyntax

/-! # Adaptive query trees with an exact depth -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Modulus

abbrev Code (Γ : Ctx) := {t : Term Γ N // ArTerm t}
abbrev Matrix (Γ : Ctx) := {p : Form Γ // QF p ∧ Arithmetic p}

/-- Queries name parameter-only terms. The children correspond to
zero and nonzero responses, respectively. -/
inductive Dialog (Γ : Ctx) (α : Type) : ℕ → Type
  | leaf (v : α) : Dialog Γ α 0
  | ask {n} (i : Code Γ) (d : Bool → Dialog Γ α n) : Dialog Γ α (n+1)

namespace Dialog

variable {Γ : Ctx} {α β δ : Type} {n m : ℕ}

def run : {n : ℕ} → Dialog Γ α n → Env Γ → (ℕ → ℕ) → α
  | _, .leaf v, _, _ => v
  | _, .ask i d, γ, x => (d (Decidable.decide (x (eval i.val γ) ≠ 0))).run γ x

def map (f : α → β) : {n : ℕ} → Dialog Γ α n → Dialog Γ β n
  | _, .leaf v => .leaf (f v)
  | _, .ask i d => .ask i fun b => map f (d b)

def join (f : α → β → δ) (e : Dialog Γ β m) :
    {n : ℕ} → Dialog Γ α n → Dialog Γ δ (m+n)
  | _, .leaf v => e.map (f v)
  | _, .ask i d => .ask i fun b => join f e (d b)

def query : {n : ℕ} → Dialog Γ (Code Γ) n → Dialog Γ (Code Γ) (n+1)
  | _, .leaf i => .ask i fun b => .leaf (if b then ⟨.succ .zero,.succ .zero⟩ else ⟨.zero,.zero⟩)
  | _, .ask i d => .ask i fun b => query (d b)

variable (γ : Env Γ) (x : ℕ → ℕ)

theorem run_map (f : α → β) (d : Dialog Γ α n) :
    (d.map f).run γ x = f (d.run γ x) := by
  induction d with
  | leaf => rfl
  | ask i d ih => rw [map,run,run,ih]

theorem run_join (f : α → β → δ) (e : Dialog Γ β m) (d : Dialog Γ α n) :
    (join f e d).run γ x = f (d.run γ x) (e.run γ x) := by
  induction d with
  | leaf v => exact run_map γ x (f v) e
  | ask i d ih => rw [join,run,run,ih]

theorem run_query (d : Dialog Γ (Code Γ) n) (b : ∀ i, x i ≤ 1) :
    eval (d.query.run γ x).val γ = x (eval (d.run γ x).val γ) := by
  induction d with
  | leaf i =>
    rw [query,run,run,run]
    split
    · change 1 = x (eval i.val γ)
      have := b (eval i.val γ)
      simp only [decide_eq_true_eq] at *
      omega
    · change 0 = x (eval i.val γ)
      simp only [decide_eq_true_eq] at *
      omega
  | ask i d ih => rw [query,run,run,ih]

def answers : {n : ℕ} → Dialog Γ α n → Env Γ → (ℕ → ℕ) → Fin n → Bool
  | _, .leaf _, _, _ => Fin.elim0
  | _, .ask i d, γ, x =>
    let b := Decidable.decide (x (eval i.val γ) ≠ 0)
    Fin.cons b ((d b).answers γ x)

def playback : {n : ℕ} → Dialog Γ α n → (Fin n → Bool) → α
  | _, .leaf v, _ => v
  | _, .ask _ d, a => (d (a 0)).playback (fun i => a i.succ)

theorem playback_answers (d : Dialog Γ α n) :
    d.playback (d.answers γ x) = d.run γ x := by
  induction d with
  | leaf => rfl
  | ask i d ih => simp only [answers,playback,Fin.cons_zero,Fin.cons_succ,ih,run]

theorem answers_bound (d : Dialog Γ α n) :
    (Set.range (d.answers γ)).ncard ≤ 2^n := by
  have a := Set.ncard_le_ncard
    (Set.subset_univ (Set.range (d.answers γ)))
  simpa using a

end Dialog

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Modulus
