module

public import Idempotent_Ultrafilters.LawLiteralNumbers

/-! # Uniform internal compilation of node and test addresses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace Circuit.Layout

variable (L : Layout N)

def slot (i k : ℕ) := Nat.pair i (k+1)

noncomputable def route (i k : ℕ) :=
  if 3 ≤ opcode L.tests.raw k ∧ L.live (L.target i (k/2)) then
    L.gate (L.target i (k/2)) else slot i k

noncomputable def tag (i j : ℕ) :=
  if L.live i then
    if j = 0 then 3 else
      if 3 ≤ opcode L.tests.raw (j-1) then 0 else opcode L.tests.raw (j-1)
  else 0

noncomputable def wires (i j m : ℕ) :=
  if j = 0 then L.route i (port L.tests.raw (port L.directory.raw (i+1) 1) m)
  else if opcode L.tests.raw (j-1) = 2 then L.route i (port L.tests.raw (j-1) m)
  else port L.tests.raw (j-1) m

noncomputable def matrix (a c : ℕ) :=
  if c = 0 then L.tag a.unpair.1 a.unpair.2
  else L.wires a.unpair.1 a.unpair.2 (c-1)

variable {k : ℕ} {i j m : Env k → ℕ}

theorem route_term (h : TransitiveZF W) {A : Env k → Layout N}
    (s : Term W fun u => (A u).shape.raw) (b : Term W fun u => (A u).tests.raw) (x : Number W i) (y : Number W j) :
    Number W fun u => (A u).route (i u) (j u) := by
  have t := port_term h s x (half_term h y)
  have a := opcode_term h b y
  have b := opcode_term h s t
  have c := constant (k := k) h 3
  exact branch ((Diagonal.le c a).and (Diagonal.le c b))
    (pair_term h t (constant h 0)) (pair_term h x (y.succ h))

theorem tag_term (h : TransitiveZF W) {A : Env k → Layout N}
    (s : Term W fun u => (A u).shape.raw) (b : Term W fun u => (A u).tests.raw) (x : Number W i) (y : Number W j) :
    Number W fun u => (A u).tag (i u) (j u) := by
  have c := constant (k := k) h 3
  have z := constant (k := k) h 0
  have t := opcode_term h b (back_term h y)
  exact branch (Diagonal.le c (opcode_term h s x))
    (branch (eq_term h y 0) c (branch (Diagonal.le c t) z t)) z

theorem wires_term (h : TransitiveZF W) {A : Env k → Layout N}
    (s : Term W fun u => (A u).shape.raw) (b : Term W fun u => (A u).tests.raw)
    (d : Term W fun u => (A u).directory.raw)
    (x : Number W i) (y : Number W j) (a : Number W m) : Number W fun u => (A u).wires (i u) (j u) (m u) := by
  have d := port_term h d (x.succ h) (constant h 1)
  have t := back_term h y
  have p := port_term h b t a
  exact branch (eq_term h y 0) (route_term h s b x (port_term h b d a))
    (branch (eq_term h (opcode_term h b t) 2) (route_term h s b x p) p)

theorem matrix_term (h : TransitiveZF W) {A : Env k → Layout N}
    (s : Term W fun u => (A u).shape.raw) (b : Term W fun u => (A u).tests.raw)
    (d : Term W fun u => (A u).directory.raw) :
    Term W fun u => code (A u).matrix := by
  apply Term.graph_by h
  apply Term.graph_by h
  have p := split_term h ((first W k).num h).lift
  have c := (first W (k+1)).num h
  let B (u : Env (k+2)) := A (drop (drop u))
  exact branch (eq_term h c 0)
    (tag_term h (A := B) s.weaken.weaken b.weaken.weaken p.1 p.2)
    (wires_term h (A := B) s.weaken.weaken b.weaken.weaken d.weaken.weaken
      p.1 p.2 (back_term h c))

theorem inside (h : TransitiveZF N) : code L.matrix ∈ N :=
  (matrix_term h (A := fun _ : Env 0 => L)
    (Term.param L.shape.inside) (Term.param L.tests.inside) (Term.param L.directory.inside)).closed
      Fin.elim0 (fun i => Fin.elim0 i)

theorem tag_at (i j : ℕ) :
    opcode (code L.matrix) (Nat.pair i j) = L.tag i j := by
  simp [opcode,code,matrix]

theorem wire_at (i j m : ℕ) :
    port (code L.matrix) (Nat.pair i j) m = L.wires i j m := by
  simp [port,code,matrix]

end Circuit.Layout

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
