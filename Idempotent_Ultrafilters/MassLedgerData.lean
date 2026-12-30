module

public import Idempotent_Ultrafilters.MassLedgerSyntax

/-! # The observable law and its Borel decoration -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

abbrev Signals (N : Set V) (B : V) := (ℕ ⊕ Member (masks N) × Member B) → Bool

namespace Syntax

variable (q : Syntax N B) (g : Member (masks N)) (t : Member B)

noncomputable def program := (q.compiled t).choose

theorem program_eq : (q.program t).raw = q.prog t.val :=
  (q.compiled t).choose_spec

noncomputable def shifted (g : Member (masks N)) (y : Signals N B) (n : ℕ) :=
  y (.inl n) ^^ Decidable.decide (nat n ∈ g.val)

noncomputable def lookup (g : Member (masks N)) (y : Signals N B) (a : V) :=
  if ha : a ∈ B then y (.inr (g,⟨a,ha⟩)) else false

noncomputable def arguments (y : Signals N B) : Law.Sample :=
  (fun s => shifted g y (numbers s),fun j => lookup g y (readAt (q.input t.val) (j/2)))

noncomputable def test (m : ℕ) (y : Signals N B) :=
  Decidable.decide ((q.program t).reads (q.arguments g t y) (q.out t.val m))

noncomputable def observe (y : Signals N B) : Sheet B
  | .inl n => shifted g y n
  | .inr (u,none) => y (.inr (g,u))
  | .inr (u,some m) => q.test g u m y

noncomputable def board (y : Signals N B) : Board N B := fun p => q.observe p.1 y p.2

theorem shifted_measurable (n : ℕ) : Measurable (fun y : Signals N B => shifted g y n) :=
  (measurable_of_countable (fun b : Bool => b ^^ Decidable.decide (nat n ∈ g.val))).comp
    (measurable_pi_apply _)

theorem lookup_measurable (a : V) : Measurable (fun y : Signals N B => lookup g y a) := by
  by_cases e : a ∈ B
  · simp only [lookup,dite_eq_left e]
    exact measurable_pi_apply _
  · simp only [lookup,dite_eq_right e]
    exact measurable_const

theorem arguments_measurable : Measurable (q.arguments g t) :=
  (Measurable.of_eval fun _ => shifted_measurable g _).prodMk
    (Measurable.of_eval fun _ => lookup_measurable g _)

theorem test_measurable (m : ℕ) : Measurable (q.test g t m) := by
  apply measurable_to_bool
  change MeasurableSet {y | q.test g t m y = true}
  simp only [test,decide_eq_true_eq]
  exact q.arguments_measurable g t ((q.program t).measurable_reads _)

theorem observe_measurable : Measurable (q.observe g) := by
  apply Measurable.of_eval
  rintro (n|⟨u,_|m⟩)
  · exact shifted_measurable _ _
  · exact measurable_pi_apply _
  · exact q.test_measurable _ _ _

theorem board_measurable : Measurable q.board :=
  Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (q.observe_measurable p.1)

end Syntax

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
