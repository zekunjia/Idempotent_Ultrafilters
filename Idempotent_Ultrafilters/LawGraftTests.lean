module

public import Idempotent_Ultrafilters.LawGraftShape

/-! # The grafted test bank

Odd rows stand for answer queries; division by two recovers the
original answer index. The positive even rows are either directories
(zero in the second component) or copies of non-query gates.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Graft

open ForcingName Set Words
open scoped Classical

variable {N : Set V} {U : ℕ → Layout N} {j : ℕ → ℕ}

set_option synthInstance.maxSize 512


def twice (x : ℕ) := x + x

def row (n r : ℕ) := twice (Nat.pair n r + 1)

def ask (k : ℕ) := twice (k / 2) + 1

theorem twice_term {k : ℕ} (h : TransitiveZF N) {i : Env k → ℕ}
    (x : Number N i) : Number N fun v => twice (i v) := plus h x x

theorem row_term {k : ℕ} (h : TransitiveZF N) {i r : Env k → ℕ}
    (x : Number N i) (y : Number N r) : Number N fun v => row (i v) (r v) :=
  twice_term h ((pair_term h x y).succ h)

section

variable (U j)

noncomputable def gateAt (n k : ℕ) :=
  if 3 ≤ opcode (U n).tests.raw k then ask k else row n (k+1)

noncomputable def control (i m : ℕ) :=
  gateAt U (block i) (port (U (block i)).tests.raw
    (port (U (block i)).directory.raw (index j i + 1) 1) m)

noncomputable def instruction (n r c : ℕ) :=
  if r = 0 then (if c = 0 then 0 else control U j n (c-1))
  else
    let op := opcode (U n).tests.raw (r-1)
    let p := port (U n).tests.raw (r-1) (c-1)
    if c = 0 then (if 3 ≤ op then 0 else op)
    else if op = 2 then gateAt U n p else p

noncomputable def tests (i c : ℕ) :=
  if i = 0 ∨ ¬i = twice (i/2) then (if c = 0 then 3 else 2)
  else instruction U j (i/2-1).unpair.1 (i/2-1).unpair.2 c

theorem tests_row (n r c : ℕ) : tests U j (row n r) c = instruction U j n r c := by
  have p : row n r / 2 = Nat.pair n r + 1 := by unfold row twice; omega
  have q : row n r ≠ 0 := by unfold row twice; omega
  rw [tests,p]
  simp only [q, false_or, Nat.add_sub_cancel, Nat.unpair_pair]
  exact ite_eq_right (not_not.mpr rfl)

theorem ask_op (i : ℕ) : opcode (code (tests U j)) (ask i) = 3 := by
  have odd : ¬ask i = twice (ask i / 2) := by unfold ask twice; omega
  simp [opcode,code,tests,odd]

theorem label_op (i : ℕ) : opcode (code (tests U j)) (row i 0) = 0 := by
  simp [opcode,code,tests_row,instruction]

theorem label_port (i m : ℕ) : port (code (tests U j)) (row i 0) m = control U j i m := by
  simp [port,code,tests_row,instruction]

theorem gate_op (n i : ℕ) : opcode (code (tests U j)) (row n (i+1)) =
    if 3 ≤ opcode (U n).tests.raw i then 0 else opcode (U n).tests.raw i := by
  simp [opcode,code,tests_row,instruction]

theorem gate_port (n i m : ℕ) : port (code (tests U j)) (row n (i+1)) m =
    if opcode (U n).tests.raw i = 2 then gateAt U n (port (U n).tests.raw i m)
    else port (U n).tests.raw i m := by
  simp [port,code,tests_row,instruction]

end

section

variable {k : ℕ} {n i r c : Env k → ℕ} (h : TransitiveZF N) (a : Coded N U j)
include h a

theorem gateAt_term (x : Number N n) (y : Number N i) :
    Number N fun v => gateAt U (n v) (i v) :=
  branch (Diagonal.le (constant h 3) (opcode_term h (array h a.tests x) y))
    ((twice_term h (half_term h y)).succ h) (row_term h x (y.succ h))

theorem control_term (x : Number N i) (y : Number N c) :
    Number N fun v => control U j (i v) (c v) := by
  have b := block_term h x
  have d := port_term h (array h a.directory b) ((index_term h a x).succ h) (constant h 1)
  exact gateAt_term h a b (port_term h (array h a.tests b) d y)

theorem instruction_term (x : Number N n) (y : Number N r) (z : Number N c) :
    Number N fun v => instruction U j (n v) (r v) (c v) := by
  have t := array h a.tests x
  have op := opcode_term h t (back_term h y)
  have p := port_term h t (back_term h y) (back_term h z)
  exact branch (eq_term h y 0)
    (branch (eq_term h z 0) (constant h 0) (control_term h a x (back_term h z)))
    (branch (eq_term h z 0) (branch (Diagonal.le (constant h 3) op) (constant h 0) op)
      (branch (eq_term h op 2) (gateAt_term h a x p) p))

theorem tests_term (x : Number N i) (y : Number N c) :
    Number N fun v => tests U j (i v) (c v) := by
  have t := half_term h x
  have p := split_term h (back_term h t)
  have d : Definable N fun v => i v = twice (i v / 2) :=
    (x.eq (twice_term h t)).congr fun _ _ => nat_inj.eq_iff
  exact branch ((eq_term h x 0).or d.neg) (branch (eq_term h y 0) (constant h 3) (constant h 2))
    (instruction_term h a p.1 p.2 y)

theorem tests_mem : code (tests U j) ∈ N := by
  suffices Term N (fun _ : Env 0 => code (tests U j)) from
    this.closed Fin.elim0 (fun i => Fin.elim0 i)
  apply Term.graph_by h
  apply Term.graph_by h
  exact tests_term h a ((first N 0).num h).lift ((first N 1).num h)

end

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Graft
