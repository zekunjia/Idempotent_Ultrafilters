module

public import Idempotent_Ultrafilters.LawLiteralEnumeration

/-! # Internal child and gate tables of the universal listing -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace Circuit.Position

open Layout

def mark : Option ℕ → ℕ
  | none => 0
  | some i => i+1

def Indexed (W : Set V) (C : Listing) := code (fun i n => mark (C.index i n)) ∈ W

namespace Library

variable (a : Library N W) (w : TransitiveZF W) (h : TransitiveZF N)
  {k : ℕ} {r b i n : Env k → ℕ}

include w

theorem shape_at (hr : Number W r) : Term W fun u => (a.row (r u)).shape.raw := by
  simpa only [readAt_graph] using (Term.param a.shapes).readAt hr w

theorem active_at (hr : Number W r) (hi : Number W i) :
    Number W fun u => active (a.row (r u)) (i u) :=
  branch (Diagonal.le (Layout.constant w 3) (opcode_term w (a.shape_at w hr) hi)) hi (Layout.constant w 0)

theorem index_at (hr : Number W r) (hb : Number W b) (hi : Number W i) (hn : Number W n) :
    Number W fun u => mark (nextAt (a.row (r u)) (r u) (b u) (i u) (n u)) := by
  have s := a.shape_at w hr
  have x := a.active_at w hr hi
  have t := port_term w s x hn
  have z := Layout.constant (k := k) w 0
  have m := branch (eq_term w hb 0)
    (branch (Circuit.below_def w s x hn) ((pair_term w hr (pair_term w hb hn)).succ w) z)
    (branch (Diagonal.le (Layout.constant w 3) (opcode_term w s t))
      ((pair_term w hr (pair_term w hb t)).succ w) z)
  convert m using 1
  funext u
  dsimp only [nextAt,Program.below,live,target,addr]
  split <;> split <;> rename_i _ v <;> simp [v,mark]

theorem index_mem : code (fun i n => mark (a.index i n)) ∈ W := by
  apply omegaGraph_of_term w
  apply Term.graph_by w
  have r := split_term w ((first W 0).num w).lift
  have b := split_term w r.2
  exact a.index_at w r.1 b.1 b.2 ((first W 1).num w)

theorem program_at (hr : Number W r) (hb : Number W b) (i : Env k → ℕ) :
    Term W fun u => (atNode h (a.row (r u)) (b u) (i u)).program.raw := by
  have t : Term W fun u => (a.row (r u)).tests.raw := by
    simpa only [readAt_graph] using (Term.param a.tests).readAt hr w
  have d : Term W fun u => (a.row (r u)).directory.raw := by
    simpa only [readAt_graph] using (Term.param a.directories).readAt hr w
  have s := a.shape_at w hr
  have c := matrix_term w (A := fun u => a.row (r u)) s t d
  convert switch_term w hb 0 s c using 1
  funext u
  dsimp only [atNode,atLive]
  split <;> rfl

theorem gate_at (hr : Number W r) (hb : Number W b) (hi : Number W i) :
    Number W fun u => (atNode h (a.row (r u)) (b u) (i u)).gate := by
  have x := a.active_at w hr hi
  convert branch (eq_term w hb 0) x (pair_term w x (Layout.constant w 0)) using 1
  funext u
  dsimp only [atNode,atLive]
  split <;> rfl

theorem labels_mem (d : System N W v R) (inc : N ⊆ W) :
    omegaGraph (fun i => (label d (a.point h i)).val) ∈ W := by
  have r := split_term w ((first W 0).num w)
  have b := split_term w r.2
  apply Program.gateLabels_mem d w inc (fun i => (a.point h i).program)
    (fun i => (a.point h i).gate)
  · exact omegaGraph_of_term w (a.program_at w h r.1 b.1 _)
  · exact omegaGraph_of_term w (a.gate_at w h r.1 b.1 b.2)
  exact fun i => (a.point h i).query

end Library

end Circuit.Position

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
