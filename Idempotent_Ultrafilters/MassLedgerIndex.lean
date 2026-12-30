module

public import Idempotent_Ultrafilters.MassLedgerAction
public import Idempotent_Ultrafilters.LawGroundSeries

/-! # From path-labelled well-founded tests to the signal syntax -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

open Layout

/-- Internal syntax with literal interpretation. Children can have
arbitrarily many addresses, and missing entries read false. -/
structure Indexing (N : Set V) (B : V) where
  term : Member B → Law.Term
  wire : V → V
  child : ∀ t j, (term t).child j =
    if e : readAt (wire t.val) j ∈ B then some (term ⟨_,e⟩) else none
  literal : TransitiveZF N → ∀ t, term t ∈ System.LiteralTerms N
  circuit : TransitiveZF N → Syntax N B
  correct : ∀ h g t m y, (circuit h).test g t m y =
    (term t).test (((fun s => Syntax.shifted g y (numbers s)),
      fun j => Syntax.lookup g y (readAt (wire t.val) j)),m)

namespace Indexing

variable (a : Indexing N B) (h : TransitiveZF N)

noncomputable def localSample (g : Member (masks N)) (t : Member B) (y : Signals N B) :
    Law.Sample :=
  (fun s => Syntax.shifted g y (numbers s),fun j => Syntax.lookup g y (readAt (a.wire t.val) j))

theorem evaluates (g : Member (masks N)) (t : Member B) (m : ℕ) (y : Signals N B) :
    (a.circuit h).test g t m y = (a.term t).test (a.localSample g t y,m) :=
  a.correct h g t m y

end Indexing

/-- A ground-indexed family of terms, closed under actual children. Any
address outside the family can be used for a missing child. There is no
restriction on the number of addresses denoting the same term. -/
structure PathFamily (N : Set V) (B : V) where
  term : Member B → Law.Term
  codes : V → External.Family
  wire : V → V
  valid : ∀ t, Layout.Ground.Coded N (term t) (codes t.val)
  labelled : ∀ {k} {a : Env k → V}, Term N a →
    Term N fun u => Layout.Ground.labels (codes (a u))
  wired : ∀ {k} {a : Env k → V}, Term N a → Term N fun u => wire (a u)
  child : ∀ t j, (term t).child j =
    if e : readAt (wire t.val) j ∈ B then some (term ⟨_,e⟩) else none

namespace PathFamily

variable (a : PathFamily N B) (h : TransitiveZF N)

noncomputable def matrix (t : V) := code (External.testsMatrix (a.codes t))

include h in
theorem matrix_term {k} {x : Env k → V} (e : Term N x) :
    Term N fun u => a.matrix (x u) := by
  apply Term.graph_by h
  apply Term.graph_by h
  exact Layout.Ground.matrix_num h (f := fun u => a.codes (x (drop (drop u))))
    (a.labelled e.weaken.weaken) ((first N k).num h).lift ((first N (k+1)).num h)

noncomputable def circuit : Syntax N B where
  prog := a.matrix
  input := a.wire
  out t m := port (a.matrix t) (port External.directoryTable.raw 1 1) m
  prog_term := a.matrix_term h
  input_term := a.wired
  out_term e n := port_term h (a.matrix_term h e) (Layout.constant h _) n
  compiled t := ⟨(Layout.Ground.compile h (a.valid t)).tests,rfl⟩

theorem gate (t : Member B) :
    ((a.circuit h).program t) = (Layout.Ground.compile h (a.valid t)).tests :=
  Program.raw_inj ((a.circuit h).program_eq t)

noncomputable def indexing : Indexing N B where
  term := a.term
  wire := a.wire
  child := a.child
  circuit := a.circuit
  literal h t := Layout.Ground.covered h (a.valid t)
  correct h g t m y := by
    rw [Syntax.test,a.gate h t]
    exact congrFun (Layout.Ground.read_test h (a.valid t)
      (External.entry_root (a.term t))) (((fun s => Syntax.shifted g y (numbers s)),
        fun j => Syntax.lookup g y (readAt (a.wire t.val) j)),m)

end PathFamily

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
