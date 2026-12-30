module

public import Idempotent_Ultrafilters.LawLiteralIndex

/-! # Global test decoding from internal tables, with no null-set qualifications -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace Circuit.Position

/-- Row programs, test roots, argument wiring and immediate children.
The test equation is pointwise, including samples outside the conull
region used to obtain realizers. -/
def CodedTests (W N : Set V) (C : Listing) :=
  Indexed W C ∧ ∃ (p : ℕ → Program N) (root : ℕ → ℕ) (wire : ℕ → ℕ → ℕ),
    omegaGraph (fun i => (p i).raw) ∈ W ∧ MapCode W root ∧ code wire ∈ W ∧
    ∀ i z m, C.tests i z m =
      (p i).test (root i) ((z.1,fun k => C.answers i z (wire i k)),m)

namespace Library

open Layout

noncomputable def board (L : Layout N) (b : ℕ) :=
  if b = 0 then L.shape else L.tests

noncomputable def start (L : Layout N) (b i : ℕ) :=
  if b = 0 then active L i else port L.directory.raw (active L i + 1) 1

def connect (b j : ℕ) := if b = 0 then j else j/2

theorem at_test (h : TransitiveZF N) (L : Layout N) (b i : ℕ) (z : Law.Sample) (m : ℕ) :
    (atNode h L b i).term.test (z,m) =
      (board L b).test (start L b i) ((z.1,fun k => z.2 (connect b k)),m) := by
  rw [atNode,atLive,board,start]
  split
  · rename_i t
    change (L.shape.tree _).test _ = _
    simp [Program.tree_test,connect,t]
  · rename_i t
    change (L.tree _).test _ = _
    simp [Layout.root,Layout.test,connect,t]

variable (a : Library N W) (w : TransitiveZF W) {k : ℕ} {r b i : Env k → ℕ}

include w

theorem board_term (hr : Number W r) (hb : Number W b) :
    Term W fun u => (board (a.row (r u)) (b u)).raw := by
  have t : Term W fun u => (a.row (r u)).tests.raw := by
    simpa only [readAt_graph] using (Term.param a.tests).readAt hr w
  convert switch_term w hb 0 (a.shape_at w hr) t using 1
  funext u
  unfold board
  split <;> rfl

theorem start_term (hr : Number W r) (hb : Number W b) (hi : Number W i) :
    Number W fun u => start (a.row (r u)) (b u) (i u) := by
  have d : Term W fun u => (a.row (r u)).directory.raw := by
    simpa only [readAt_graph] using (Term.param a.directories).readAt hr w
  have t := a.active_at w hr hi
  exact branch (eq_term w hb 0) t (port_term w d (t.succ w) (Layout.constant w 1))

theorem coded {h : TransitiveZF N} {C : Listing} (s : Lists (a.point h) C) (eq : C.index = a.index) :
    CodedTests W N C := by
  have r := split_term w ((first W 0).num w)
  have b := split_term w r.2
  refine ⟨by unfold Indexed; rw [eq]; exact a.index_mem w,
    fun j => board (a.row j.unpair.1) j.unpair.2.unpair.1,
    fun j => start (a.row j.unpair.1) j.unpair.2.unpair.1 j.unpair.2.unpair.2,
    fun j => connect j.unpair.2.unpair.1,omegaGraph_of_term w (a.board_term w r.1 b.1),
    omegaGraph_of_term w (a.start_term w r.1 b.1 b.2),?_,?_⟩
  · apply omegaGraph_of_term w
    apply Term.graph_by w
    have j := (first W 1).num w
    exact branch (eq_term w b.1.lift 0) j (half_term w j)
  intro j z m
  rw [Listing.tests,s.eq]
  exact at_test h _ _ _ (z.1,C.answers j z) m

end Library

end Circuit.Position

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
