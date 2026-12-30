module

public import Idempotent_Ultrafilters.LawLiteralTree

/-! # Addresses for a countable array of independent Boolean tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.External

open ForcingName Set Words
open scoped Classical

/-- Odd addresses read the original child-answer coordinates under
division by two. An even address is never used as a child-answer query,
except for the isolated program root. -/
inductive Place where
  | header
  | sink
  | ask (n : ℕ)
  | label (i : ℕ)
  | gate (k : ℕ)
  deriving Inhabited

def address : Place → ℕ
  | .header => 0
  | .sink => 2
  | .ask n => 2*n+1
  | .label i => 4*i+4
  | .gate k => 4*k+6

theorem address_injective : Function.Injective address := by
  intro a b
  cases a <;> cases b <;> simp [address] <;> omega

noncomputable def decode := Function.invFun address

theorem decode_address (p : Place) : decode (address p) = p :=
  Function.leftInverse_invFun address_injective p

abbrev Family := ℕ → ℕ → Tree ℕ

def descend : Tree ℕ → ℕ → Tree ℕ
  | .nor f,n => f n
  | _,_ => .zero

def walk (q : Tree ℕ) : List ℕ → Tree ℕ
  | [] => q
  | n :: l => descend (walk q l) n

def start (i m : ℕ) := Nat.pair (Nat.pair i m) 0

def next (k n : ℕ) := Nat.pair k.unpair.1 (Encoding.extend k.unpair.2 n)

variable (F : Family)

def nodeAt (k : ℕ) :=
  walk (F k.unpair.1.unpair.1 k.unpair.1.unpair.2) (Encoding.path k.unpair.2)

theorem at_start (i m : ℕ) : nodeAt F (start i m) = F i m := by
  simp [nodeAt,start,Encoding.path,walk]

theorem at_next (k n : ℕ) : nodeAt F (next k n) = descend (nodeAt F k) n := by
  simp [nodeAt,next,Encoding.path_extend,walk]

def location (k : ℕ) := match nodeAt F k with
  | .ask j => Place.ask j
  | _ => Place.gate k

def op : Place → ℕ
  | .header | .ask _ => 3
  | .sink | .label _ => 0
  | .gate k => match nodeAt F k with
    | .nor _ => 2
    | .bit _ => 1
    | _ => 0

noncomputable def wire : Place → ℕ → ℕ
  | .header,_ | .ask _,_ | .sink,_ => address .sink
  | .label i,m => address (location F (start i m))
  | .gate k,n => match nodeAt F k with
    | .bit w => numbers w
    | .nor _ => address (location F (next k n))
    | _ => address .sink

noncomputable def testsMatrix (i : ℕ) : ℕ → ℕ
  | 0 => op F (decode i)
  | m+1 => wire F (decode i) m

theorem tests_op (i : ℕ) : opcode (code (testsMatrix F)) i = op F (decode i) := by
  simp [testsMatrix,opcode,code]

theorem tests_port (i n : ℕ) : port (code (testsMatrix F)) i n = wire F (decode i) n := by
  simp [testsMatrix,port,code]

theorem test_edges (p : Place) (j : ℕ) :
    edge (code (testsMatrix F)) j (address p) ↔ 2 ≤ op F p ∧ ∃ m, wire F p m = j := by
  simp only [edge,tests_op,tests_port,decode_address]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.External
