module

public import Idempotent_Ultrafilters.MassLedgerSpace
public import Idempotent_Ultrafilters.LawGroundMass

/-! # Compiling ground Boolean tests on arbitrary answer coordinates -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

/-- A separate ground circuit per address, with input wires labelled by
answer coordinates. Labels outside the index set stand for false. -/
structure Syntax (N : Set V) (B : V) where
  prog : V → V
  input : V → V
  out : V → ℕ → ℕ
  prog_term : ∀ {k} {a : Env k → V}, Term N a → Term N fun u => prog (a u)
  input_term : ∀ {k} {a : Env k → V}, Term N a → Term N fun u => input (a u)
  out_term : ∀ {k} {a : Env k → V} {i : Env k → ℕ}, Term N a → Number N i →
    Number N fun u => out (a u) (i u)
  compiled : ∀ a : Member B, ∃ P : Program N, P.raw = prog a.val

namespace Model

variable (d)

noncomputable def atom (a : V) := constant (bit N (coords N d.B) a)
noncomputable def flip (g : V) (i : ℕ) :=
  if nat i ∈ g then Mass.diff (constant d.stage.X) (d.atom (nat i)) else d.atom (nat i)
noncomputable def answer (g a : V) :=
  if a ∈ d.B then d.atom (ZFSet.pair g a) else constant ∅

variable {k : ℕ} {a b g p x y : Env k → V} {i : Env k → ℕ}

theorem if_mem (ha : Term N a) (hb : Term N b) (tx : Term N x) (ty : Term N y) :
    Term N fun u => if a u ∈ b u then x u else y u := by
  apply Term.of_graph
  · intro u hu
    split
    · exact tx.closed _ hu
    · exact ty.closed _ hu
  have e := ha.weaken.mem hb.weaken
  apply ((e.and ((first N k).eq tx.weaken)).or (e.neg.and ((first N k).eq ty.weaken))).congr
  intro u _
  change ((_ ∧ u 0 = x (drop u)) ∨ (_ ∧ u 0 = y (drop u))) ↔
    u 0 = if a (drop u) ∈ b (drop u) then x (drop u) else y (drop u)
  by_cases c : a (drop u) ∈ b (drop u) <;> simp [c]

theorem atom_term (ha : Term N a) : Term N fun u => d.atom (a u) :=
  constant_term d.model (bit_term d.model (Term.param (coords_mem d.model d.mb)) ha)

theorem flip_term (hg : Term N g) (hi : Number N i) : Term N fun u => d.flip (g u) (i u) :=
  if_mem hi hg (diff_term d.model (Term.param (constant_mem d.model d.stage.alg.space))
    (d.atom_term hi)) (d.atom_term hi)

theorem answer_term (hg : Term N g) (ha : Term N a) :
    Term N fun u => d.answer (g u) (a u) :=
  if_mem ha (Term.param d.mb) (d.atom_term (hg.pair ha d.model))
    (Term.param (constant_mem d.model d.model.empty))

noncomputable def step (g b p : V) (i : ℕ) (x : V) :=
  if opcode p i = 0 then constant ∅
  else if opcode p i = 1 then d.flip g (port p i 0)
  else if opcode p i = 2 then Mass.diff (constant d.stage.X) (d.merge (inputs p i x))
  else d.answer g (readAt b (i/2))

theorem step_term (hg : Term N g) (hb : Term N b) (hp : Term N p) (hi : Number N i)
    (hx : Term N x) : Term N fun u => d.step (g u) (b u) (p u) (i u) (x u) := by
  have h := d.model
  have c := opcode_term h hp hi
  apply switch_term h c 0 (Term.param (constant_mem h h.empty))
  apply switch_term h c 1 (d.flip_term hg (port_term h hp hi (Layout.constant h 0)))
  exact switch_term h c 2
    (diff_term h (Term.param (constant_mem h d.stage.alg.space))
      (d.merge_term (inputs_term h hp hi hx)))
    (d.answer_term hg (hb.readAt (Layout.half_term h hi) h))

end Model

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
