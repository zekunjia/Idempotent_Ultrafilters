module

public import Idempotent_Ultrafilters.LawLiteralMatrix

/-! # Well-foundedness of the compiled program -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace Circuit.Layout

variable (L : Layout N)

theorem query_at {i : ℕ} (a : L.live i) :
    opcode (code L.matrix) (L.gate i) = 3 := by
  simp [gate,tag_at,tag,a]

theorem aux_at {i : ℕ} (a : L.live i) (k : ℕ) :
    opcode (code L.matrix) (slot i k) =
      if 3 ≤ opcode L.tests.raw k then 0 else opcode L.tests.raw k := by
  simp [slot,tag_at,tag,a]

theorem aux_wire (i k m : ℕ) :
    port (code L.matrix) (slot i k) m =
      if opcode L.tests.raw k = 2 then L.route i (port L.tests.raw k m)
      else port L.tests.raw k m := by
  simp [slot,wire_at,wires]

theorem route_acc (i : ℕ)
    (below : ∀ n, L.live (L.target i n) → Acc (edge (code L.matrix)) (L.gate (L.target i n)))
    (k : ℕ) (a : Acc (edge (code L.matrix)) (slot i k)) :
    Acc (edge (code L.matrix)) (L.route i k) := by
  unfold route
  split
  · rename_i b
    exact below _ b.2
  · exact a

theorem founded : WellFounded (edge (code L.matrix)) := by
  have all : ∀ i j, Acc (edge (code L.matrix)) (Nat.pair i j) := by
    intro i
    induction i using L.shape.founded.induction with
    | h i ih =>
      by_cases a : L.live i
      · have below : ∀ n, L.live (L.target i n) →
            Acc (edge (code L.matrix)) (L.gate (L.target i n)) :=
          fun n _ => ih _ ⟨le_trans (by decide : 2 ≤ 3) a,n,rfl⟩ 0
        have aux : ∀ k, Acc (edge (code L.matrix)) (slot i k) := by
          intro k
          induction k using L.tests.founded.induction with
          | h k hk =>
            constructor
            rintro _ ⟨t,m,rfl⟩
            rw [L.aux_at a] at t
            have c : opcode L.tests.raw k = 2 := by split at t <;> omega
            rw [L.aux_wire,ite_eq_left c]
            exact L.route_acc i below _ (hk _ ⟨c.ge,m,rfl⟩)
        rintro (_|k)
        · constructor
          rintro _ ⟨_,m,rfl⟩
          rw [wire_at,wires,ite_eq_left rfl]
          exact L.route_acc i below _ (aux _)
        · exact aux k
      · intro j
        constructor
        rintro _ ⟨t,_⟩
        simp [tag_at,tag,a] at t
  constructor
  intro n
  simpa only [Nat.pair_unpair] using all n.unpair.1 n.unpair.2

noncomputable def program (h : TransitiveZF N) : Program N where
  matrix := L.matrix
  inside := L.inside h
  founded := L.founded
  root := (L.query_at (i := 0) L.shape.root).ge

end Circuit.Layout

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
