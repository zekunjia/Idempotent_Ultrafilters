module

public import Idempotent_Ultrafilters.MassRowAtoms
public import Idempotent_Ultrafilters.UniverseInternalFoldTotal

/-! # Countable programs on atoms, Boolean gates and oracle gates -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

/-- Row zero of each instruction gives its opcode. The remaining
entries are the input port numbers, or a coordinate for an atom. -/
noncomputable def opcode (p : V) (i : ℕ) := num (readAt (readAt p i) 0)
noncomputable def port (p : V) (i j : ℕ) := num (readAt (readAt p i) (j+1))

def edge (p : V) (j i : ℕ) : Prop := 2 ≤ opcode p i ∧ ∃ m, port p i m = j

noncomputable def inputs (p : V) (i : ℕ) (x : V) :=
  omegaGraph fun j => readAt x (port p i j)

variable {k : ℕ} {p x y : Env k → V} {i j : Env k → ℕ}

theorem opcode_term (h : TransitiveZF N) (hp : Term N p) (hi : Number N i) :
    Number N fun u => opcode (p u) (i u) :=
  ((hp.readAt hi h).readAt (i := fun _ => 0) (Term.param (nat_mem_model h 0)) h).num h

theorem port_term (h : TransitiveZF N) (hp : Term N p) (hi : Number N i) (hj : Number N j) :
    Number N fun u => port (p u) (i u) (j u) :=
  ((hp.readAt hi h).readAt (hj.succ h) h).num h

theorem edge_def (h : TransitiveZF N) (hp : Term N p) (hj : Number N j) (hi : Number N i) :
    Definable N fun u => edge (p u) (j u) (i u) := by
  refine (Diagonal.le (a := fun _ => 2) (Term.param (nat_mem_model h 2))
    (opcode_term h hp hi)).and ?_
  apply exNat h
  exact ((port_term h hp.weaken hi.lift ((first N k).num h)).eq hj.lift).congr
    fun _ _ => nat_inj.eq_iff

theorem inputs_term (h : TransitiveZF N) (hp : Term N p) (hi : Number N i) (hx : Term N x) :
    Term N fun u => inputs (p u) (i u) (x u) := by
  unfold inputs
  apply Term.graph_by h
  exact hx.weaken.readAt (port_term h hp.weaken hi.lift ((first N k).num h)) h

theorem switch_term (h : TransitiveZF N) (hi : Number N i) (a : ℕ)
    (hx : Term N x) (hy : Term N y) : Term N fun u => if i u = a then x u else y u := by
  apply Term.of_graph
  · intro u hu
    split
    · exact hx.closed _ hu
    · exact hy.closed _ hu
  have e : Definable N fun u : Env (k+1) => i (drop u) = a :=
    (hi.lift.eq (Term.param (nat_mem_model h a))).congr fun _ _ => nat_inj.eq_iff
  apply ((e.and ((first N k).eq hx.weaken)).or (e.neg.and ((first N k).eq hy.weaken))).congr
  intro u _
  change ((_ ∧ u 0 = x (drop u)) ∨ (_ ∧ u 0 = y (drop u))) ↔
    u 0 = if i (drop u) = a then x (drop u) else y (drop u)
  by_cases b : i (drop u) = a <;> simp [b]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
