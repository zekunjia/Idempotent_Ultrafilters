module

public import Idempotent_Ultrafilters.MassLedgerIndex

/-! # A single ground set of addresses for all well-founded terms -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Registry

noncomputable def block (L : Layout N) :=
  ZFSet.pair L.shape.raw (ZFSet.pair L.tests.raw L.directory.raw)

noncomputable def address (L : Layout N) (i : ℕ) := ZFSet.pair (block L) (nat i)

def Valid (N : Set V) (x : V) :=
  ∃ (L : Layout N) (i : ℕ), L.live i ∧ x = address L i

theorem inject {L J : Layout N} {i j : ℕ} (e : address L i = address J j) :
    L = J ∧ i = j := by
  simp only [address,block,ZFSet.pair_inj,nat_inj.eq_iff] at e
  exact ⟨by
    have a := Program.raw_inj e.1.1
    have b := Program.raw_inj e.1.2.1
    have c := Program.raw_inj e.1.2.2
    cases L; cases J
    simp_all,e.2⟩

theorem inside (h : TransitiveZF N) :
    ∃ B ∈ N, ∀ x, x ∈ B ↔ Valid N x := by
  obtain ⟨P,mP,_,p⟩ := Program.library h
  obtain ⟨U,mU,u⟩ := cross_mem h mP mP
  obtain ⟨T,mT,t⟩ := cross_mem h mP mU
  obtain ⟨X,mX,r⟩ := cross_mem h mT h.infinity
  have a := first N 0
  have b := Diagonal.le (Layout.constant h 3)
    (opcode_term h ((a.leftPart h).leftPart h) ((a.rightPart h).num h))
  obtain ⟨B,mB,eq⟩ := b.separate h mX
  refine ⟨B,mB,fun x => ?_⟩
  rw [eq,r]
  constructor
  · rintro ⟨⟨z,hz,k,hk,rfl⟩,e⟩
    obtain ⟨i,rfl⟩ := mem_omega.mp hk
    obtain ⟨v,hv,w,hw,rfl⟩ := (t _).mp hz
    obtain ⟨y,hy,d,hd,rfl⟩ := (u _).mp hw
    obtain ⟨A,rfl⟩ := (p _).mp hv
    obtain ⟨C,rfl⟩ := (p _).mp hy
    obtain ⟨D,rfl⟩ := (p _).mp hd
    exact ⟨⟨A,C,D⟩,i,by simpa only [leftPart_pair,rightPart_pair,num_nat,Layout.live] using e,rfl⟩
  rintro ⟨L,i,hi,rfl⟩
  have m (Q : Program N) := (p _).mpr ⟨Q,rfl⟩
  exact ⟨⟨_,(t _).mpr ⟨_,m L.shape,_,(u _).mpr
    ⟨_,m L.tests,_,m L.directory,rfl⟩,rfl⟩,_,nat_mem_omega i,rfl⟩,
    by simpa only [address,block,leftPart_pair,rightPart_pair,num_nat,Layout.live] using hi⟩

noncomputable def carrier (h : TransitiveZF N) : V := (inside h).choose

variable (h : TransitiveZF N)

theorem mem : carrier h ∈ N := (inside h).choose_spec.1

theorem index (x : V) : x ∈ carrier h ↔ Valid N x := (inside h).choose_spec.2 x

theorem live (L : Layout N) (i : ℕ) : address L i ∈ carrier h ↔ L.live i := by
  rw [index]
  refine ⟨?_,fun b => ⟨L,i,b,rfl⟩⟩
  rintro ⟨J,j,p,e⟩
  obtain ⟨rfl,rfl⟩ := inject e
  exact p

end Registry

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
