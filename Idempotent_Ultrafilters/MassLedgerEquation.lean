module

public import Idempotent_Ultrafilters.MassLedgerData
public import Idempotent_Ultrafilters.MassLedgerFold

/-! # Internal streams for equality of tests and answers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Model

variable (d) (q : Syntax N d.B)

noncomputable def test (a : V) (i : ℕ) :=
  d.output (leftPart a) (q.input (rightPart a)) (q.prog (rightPart a)) (q.out (rightPart a) i)

noncomputable def equation (a : V) (i : ℕ) : V :=
  let t := d.test q a i
  let s := d.atom a
  Mass.diff (constant d.stage.X) (Mass.join (Mass.diff t s) (Mass.diff s t))

theorem equation_term {k} {a : Env k → V} {i : Env k → ℕ} (ha : Term N a) (hi : Number N i) :
    Term N fun u => d.equation q (a u) (i u) := by
  have h := d.model
  have b := ha.rightPart h
  have t := d.output_term (ha.leftPart h) (q.input_term b) (q.prog_term b) (q.out_term b hi)
  have s := d.atom_term ha
  exact diff_term h (Term.param (constant_mem h d.stage.alg.space))
    (join_term h (diff_term h t s) (diff_term h s t))

end Model

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
