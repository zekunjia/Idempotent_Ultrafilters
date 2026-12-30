module

public import Idempotent_Ultrafilters.MassLedgerRegistryWire

/-! # Literal interpretation of the universal registry -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry

open ForcingName Set Words Law.Orbit Circuit
open scoped Classical

variable {N : Set V}

set_option synthInstance.maxSize 512

variable (h : TransitiveZF N)

theorem represents (x : Member (carrier h)) :
    ∃ t : Law.Term, ∀ (L : Layout N) (i : ℕ), x.val = address L i → t = L.tree i := by
  obtain ⟨L,i,_,e⟩ := (index h x.val).mp x.property
  refine ⟨L.tree i,?_⟩
  intro J j eq
  obtain ⟨rfl,rfl⟩ := inject (e.symm.trans eq)
  rfl

noncomputable def decode (x : Member (carrier h)) := (represents h x).choose

theorem decode_at {x : Member (carrier h)} {L : Layout N} {i : ℕ}
    (eq : x.val = address L i) : decode h x = L.tree i :=
  (represents h x).choose_spec L i eq

noncomputable def indexing : Indexing N (carrier h) where
  term := decode h
  wire := wire
  circuit _ := circuit h
  child t j := by
    obtain ⟨L,i,hi,e⟩ := (index h _).mp t.property
    have a := (congrArg (fun x => readAt (wire x) j) e).trans (wire_at L i j)
    rw [decode_at h e,L.child hi j,a]
    by_cases b : L.live (L.target i j)
    · have p := (live h _ _).mpr b
      rw [ite_eq_left b,dite_eq_left p]
      exact congrArg some (decode_at h (x := ⟨_,p⟩) (L := L) (i := L.target i j) rfl).symm
    rw [ite_eq_right b,dite_eq_right (mt (live h _ _).mp b)]
  literal w t := by
    obtain ⟨L,i,hi,e⟩ := (index h _).mp t.property
    rw [decode_at h e]
    exact System.layout_mem w L hi
  correct _ g t m y := by
    obtain ⟨L,i,_,e⟩ := (index h _).mp t.property
    have a : (circuit h).out t.val m = port L.tests.raw (port L.directory.raw (i+1) 1) m := by
      change out t.val m = _
      rw [e,out_at]
    rw [Syntax.test,program_at h e,decode_at h e,L.root,a]
    rfl

theorem value {x : Member (carrier h)} {L : Layout N} {i : ℕ}
    (eq : x.val = address L i) : (indexing h).term x = L.tree i :=
  decode_at h eq

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry
