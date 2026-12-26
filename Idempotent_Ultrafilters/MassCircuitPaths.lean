module

public import Idempotent_Ultrafilters.MassCircuitTree
public import Idempotent_Ultrafilters.MassCircuitTable

/-! # Numbering paths in grafted test trees -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law Law.Orbit

namespace Encoding

variable (E : Encoding) (c : Word ↪ ℕ) (t : Law.Term)

def path : ℕ → List ℕ
  | 0 => []
  | i+1 => (Encodable.decode (α := List ℕ) i).getD []

def extend (i m : ℕ) := Encodable.encode (m :: path i) + 1

theorem path_extend (i m : ℕ) : path (extend i m) = m :: path i := by
  simp [path,extend]

def walk : List ℕ → Tree Law.Term
  | [] => .ask t
  | m :: l => (walk l).down E m

def node (i : ℕ) := E.walk t (path i)

@[simp] theorem node_root : E.node t 0 = .ask t := rfl

theorem node_extend (i m : ℕ) :
    E.node t (extend i m) = (E.node t i).down E m := by rw [node,path_extend,walk]; rfl

def matrix (i : ℕ) : ℕ → ℕ
  | 0 => (E.node t i).instruction
  | m+1 => match E.node t i with
    | .bit w => c w
    | _ => extend i m

noncomputable abbrev raw := code (E.matrix c t)

@[simp] theorem op (i : ℕ) : opcode (E.raw c t) i = (E.node t i).instruction := by
  simp [opcode,raw,code,matrix]

theorem atom {i : ℕ} {w} (a : E.node t i = .bit w) : port (E.raw c t) i 0 = c w := by
  simp [port,raw,code,matrix,a]

theorem branch {i : ℕ} (a : 2 ≤ (E.node t i).instruction) (m : ℕ) :
    port (E.raw c t) i m = extend i m := by
  simp only [port,raw,code,readAt_graph,num_nat,matrix]
  cases b : E.node t i <;> simp [b,Tree.instruction] at a ⊢

end Encoding

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
