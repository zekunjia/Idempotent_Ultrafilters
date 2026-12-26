module

public import Idempotent_Ultrafilters.MassCircuitBorel

/-! # Grafting Boolean programs onto terms -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law Law.Orbit

/-- Explicit codes are input data; no effective selector for Borel
codes is required. -/
structure Encoding where
  test : Law.Term → ℕ → Tree ℕ
  correct : ∀ t m (z : Sample), Tree.holds z.1 z.2 (test t m) ↔ t.test (z,m) = true

noncomputable def arbitraryEncoding : Encoding :=
  ⟨fun t m => (Tree.for_test t m).choose,fun t m => (Tree.for_test t m).choose_spec⟩

namespace Tree

def fill (t : Law.Term) : Tree ℕ → Tree Law.Term
  | .zero => .zero
  | .bit w => .bit w
  | .ask n => ((t.child n).map ask).getD .zero
  | .nor f => .nor (fun i => fill t (f i))

theorem holds_fill (u : Word → Bool) (v : Law.Term → Bool) (t : Law.Term) (q : Tree ℕ) :
    holds u v (fill t q) ↔ holds u (fun n => ((t.child n).map v).getD false) q := by
  induction q with
  | zero | bit => rfl
  | ask n => cases h : t.child n <;> simp [fill,h,holds]
  | nor f ih => simp only [fill,holds,ih]

def instruction : Tree Law.Term → ℕ
  | .zero => 0
  | .bit _ => 1
  | .nor _ => 2
  | .ask _ => 3

def down (E : Encoding) : Tree Law.Term → ℕ → Tree Law.Term
  | .zero, _ | .bit _, _ => .zero
  | .ask t, m => fill t (E.test t m)
  | .nor f, m => f m

def Sub (E : Encoding) (q p : Tree Law.Term) : Prop :=
  2 ≤ p.instruction ∧ ∃ m, p.down E m = q

theorem acc_fill (E : Encoding) (t : Law.Term)
    (ih : ∀ s, s < t → Acc (Sub E) (.ask s)) (q : Tree ℕ) : Acc (Sub E) (fill t q) := by
  have z : Acc (Sub E) .zero := .intro _ fun _ e => by simp [Sub,instruction] at e
  induction q with
  | zero => exact z
  | bit w => exact .intro _ fun _ e => by simp [Sub,fill,instruction] at e
  | ask i =>
    cases e : t.child i with
    | none => simpa [fill,e] using z
    | some s => simpa [fill,e] using ih s (Law.Term.child_lt e)
  | nor f a =>
    refine .intro _ ?_
    rintro _ ⟨_,m,rfl⟩
    exact a m

theorem founded (E : Encoding) : WellFounded (Sub E) := by
  have a (t : Law.Term) : Acc (Sub E) (.ask t) := by
    induction t using WellFoundedLT.induction with
    | ind t ih =>
      refine .intro _ ?_
      rintro _ ⟨_,m,rfl⟩
      exact acc_fill E t ih _
  constructor
  intro q
  induction q with
  | zero | bit => exact .intro _ fun _ e => by simp [Sub,instruction] at e
  | ask t => exact a t
  | nor f ih =>
    refine .intro _ ?_
    rintro _ ⟨_,m,rfl⟩
    exact ih m

end Tree

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
