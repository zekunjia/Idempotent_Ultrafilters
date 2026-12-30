module

public import Idempotent_Ultrafilters.MassLedgerRegistry

/-! # Uniform projection of input wires and programs from registry addresses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry

open ForcingName Set Words Law.Orbit Circuit
open scoped Classical

variable {N : Set V}

set_option synthInstance.maxSize 512

noncomputable def wire (x : V) :=
  omegaGraph fun j =>
    ZFSet.pair (leftPart x) (nat (port (leftPart (leftPart x)) (num (rightPart x)) j))

theorem wire_at (L : Layout N) (i j : ℕ) :
    readAt (wire (address L i)) j = address L (L.target i j) := by
  simp only [wire,address,block,readAt_graph,leftPart_pair,rightPart_pair,num_nat,Layout.target]

noncomputable def prog (x : V) := leftPart (rightPart (leftPart x))

noncomputable def out (x : V) (m : ℕ) :=
  port (prog x) (port (rightPart (rightPart (leftPart x))) (num (rightPart x)+1) 1) m

theorem prog_at (L : Layout N) (i : ℕ) : prog (address L i) = L.tests.raw := by
  simp only [prog,address,block,leftPart_pair,rightPart_pair]

theorem out_at (L : Layout N) (i m : ℕ) :
    out (address L i) m = port L.tests.raw (port L.directory.raw (i+1) 1) m := by
  simp only [out,prog,address,block,leftPart_pair,rightPart_pair,num_nat]

variable (h : TransitiveZF N)

include h in
theorem wire_term {k} {a : Env k → V} (e : Term N a) :
    Term N fun v => wire (a v) := by
  apply Term.graph_by h
  have p := (e.leftPart h).weaken
  exact p.pair (port_term h (p.leftPart h) ((e.weaken.rightPart h).num h)
    ((first N k).num h)) h

noncomputable def circuit : Syntax N (carrier h) where
  prog := prog
  input := wire
  out := out
  prog_term e := ((e.leftPart h).rightPart h).leftPart h
  input_term := wire_term h
  out_term e n := port_term h (((e.leftPart h).rightPart h).leftPart h)
    (port_term h (((e.leftPart h).rightPart h).rightPart h)
      (((e.rightPart h).num h).succ h) (Layout.constant h 1)) n
  compiled x := by
    obtain ⟨L,i,_,e⟩ := (index h x.val).mp x.property
    exact ⟨L.tests,by rw [e,prog_at]⟩

theorem program_at {x : Member (carrier h)} {L : Layout N} {i : ℕ}
    (eq : x.val = address L i) : (circuit h).program x = L.tests := by
  refine Program.raw_inj (((circuit h).program_eq x).trans ?_)
  change prog x.val = _
  rw [eq,prog_at]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry
