module

public import Idempotent_Ultrafilters.LawLiteralFounded

/-! # The compiler preserves all Boolean tests before taking any law -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace Circuit.Layout

variable (L : Layout N) (h : TransitiveZF N)

theorem reads_route {i : ℕ} (a : L.live i) (z : Law.Sample) (k : ℕ) :
    (L.program h).reads z (L.route i k) ↔
      L.tests.reads (z.1,fun j => L.inputs i z.2 (j/2)) k := by
  induction k using L.tests.founded.induction with
  | h k ih =>
    rw [Program.reads_eq,Program.reads_eq L.tests]
    change (if opcode (code L.matrix) _ = 0 then _ else
      if opcode (code L.matrix) _ = 1 then _ else
      if opcode (code L.matrix) _ = 2 then _ else _) ↔ _
    by_cases t : 3 ≤ opcode L.tests.raw k
    · have z0 : opcode L.tests.raw k ≠ 0 := by omega
      have z1 : opcode L.tests.raw k ≠ 1 := by omega
      have z2 : opcode L.tests.raw k ≠ 2 := by omega
      by_cases b : L.live (L.target i (k/2))
      · simp [route,t,b,L.query_at b,z0,z1,z2,inputs]
      · simp [route,t,b,L.aux_at a,z0,z1,z2,inputs]
    have eq : L.route i k = slot i k := by simp [route,t]
    rw [eq,L.aux_at a,ite_eq_right t]
    have wire : ∀ m, port (L.program h).raw (slot i k) m =
        if opcode L.tests.raw k = 2 then L.route i (port L.tests.raw k m)
        else port L.tests.raw k m := L.aux_wire i k
    by_cases b : opcode L.tests.raw k = 2
    · simp only [b,wire,ite_eq_left,OfNat.ofNat_ne_zero,ite_false,OfNat.ofNat_ne_one]
      exact not_congr (exists_congr fun m => ih _ ⟨b.ge,m,rfl⟩)
    · rcases (show opcode L.tests.raw k = 0 ∨ opcode L.tests.raw k = 1 by omega) with c|c <;>
        simp [wire,c]

theorem compiles : L.Compiles (L.program h) where
  query _ a := (L.query_at a).ge
  exact_test i a z m := by
    rw [Program.tree_test]
    have wire : port (L.program h).raw (L.gate i) m =
        L.route i (port L.tests.raw (port L.directory.raw (i+1) 1) m) := by
      change port (code L.matrix) (Nat.pair i 0) m = _
      rw [wire_at,wires,ite_eq_left rfl]
    apply Bool.eq_iff_iff.mpr
    simp only [test,Program.test,wire,decide_eq_true_eq]
    exact (L.reads_route h a z _).symm

end Circuit.Layout

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
