module

public import Idempotent_Ultrafilters.LawProgramMain

/-! # Well-founded test trees with separate child slots and gate addresses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace Circuit

/-- Three countable tables: the tree, its Borel tests, and a directory
of test addresses. A non-query target in the tree table marks an absent
child. The shape does not come from transitive circuit reachability. -/
structure Layout (N : Set V) where
  shape : Program N
  tests : Program N
  directory : Program N

namespace Layout

variable (L : Layout N)

def gate (_L : Layout N) (i : ℕ) := Nat.pair i 0

noncomputable def target (i n : ℕ) := port L.shape.raw i n

def live (i : ℕ) := 3 ≤ opcode L.shape.raw i

noncomputable def test (i : ℕ) (z : Law.Sample × ℕ) : Bool :=
  L.tests.test (port L.directory.raw (i+1) 1) ((z.1.1,fun j => z.1.2 (j / 2)),z.2)

theorem measurable (i : ℕ) : Measurable (L.test i) :=
  (L.tests.measurable_test _).comp (f := fun z : Law.Sample × ℕ =>
    ((z.1.1,fun j => z.1.2 (j / 2)),z.2)) (by fun_prop)

noncomputable def node (i : ℕ)
    (rec : ∀ j, edge L.shape.raw j i → Law.Term) : Law.Term :=
  .node (L.test i) (L.measurable i) fun n =>
    if a : L.live i ∧ L.live (L.target i n) then
      some (rec _ ⟨le_trans (by decide : 2 ≤ 3) a.1,n,rfl⟩) else none

noncomputable def tree : ℕ → Law.Term :=
  L.shape.founded.fix (C := fun _ => Law.Term) L.node

theorem child {i : ℕ} (hi : L.live i) (n : ℕ) :
    (L.tree i).child n =
      if L.live (L.target i n) then some (L.tree (L.target i n)) else none := by
  conv => lhs; rw [tree,WellFounded.fix_eq,node,Law.Term.child]
  by_cases a : L.live (L.target i n) <;> simp [a,hi,tree]; rfl

theorem root (i : ℕ) : (L.tree i).test = L.test i := by
  rw [tree,WellFounded.fix_eq]
  rfl

noncomputable def inputs (i : ℕ) (β : ℕ → Bool) (n : ℕ) : Bool :=
  if L.live (L.target i n) then β (L.gate (L.target i n)) else false

/-- A purely Boolean compilation certificate. It speaks about arbitrary
assignments, not measures, realizers, generic filters, or null events. -/
structure Compiles (P : Program N) : Prop where
  query : ∀ i, L.live i → 3 ≤ opcode P.raw (L.gate i)
  exact_test : ∀ i, L.live i → ∀ (z : Law.Sample) m,
    L.test i ((z.1,L.inputs i z.2),m) = (P.tree (L.gate i)).test (z,m)

end Layout

/-- A position in the library. The native case is retained as a sublanguage,
not used as a syntactic characterization of every well-founded tree. -/
inductive Slot (P : Program N) (k : ℕ) where
  | native
  | literal (L : Layout N) (i : ℕ) (hi : L.live i) (hc : L.Compiles P) (hk : L.gate i = k)

namespace Slot

variable {P : Program N} {k : ℕ}

noncomputable def term : Slot P k → Law.Term
  | .native => P.tree k
  | .literal L i _ _ _ => L.tree i

end Slot

end Circuit

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
