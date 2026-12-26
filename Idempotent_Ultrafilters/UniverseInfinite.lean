module

public import Idempotent_Ultrafilters.UniverseMaximal
public import Idempotent_Ultrafilters.UniverseSequence
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Finite.Lattice

/-! # Infinite reservoirs and the almost inclusion relation in set theory -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {k : ℕ} {a b : Env k → Set ℕ}

theorem infinite_def (h : TransitiveZF M) (ha : RealTerm M a) :
    Definable M (fun v => (a v).Infinite) := by
  have e : Definable M fun v => ∀ i : ℕ, ∃ j ∈ a v, i < j := by
    apply allNat h
    apply exNat h
    have hj := (first M (k+1)).num h
    exact (FilterTest.digit hj ha.weaken.weaken).and
      (((((first M k).num h).lift).mem hj).congr fun _ _ => nat_mem)
  apply e.congr
  intro v _
  constructor
  · intro hem hf
    obtain ⟨n,hn⟩ := hf.bddAbove
    obtain ⟨i,hi,he⟩ := hem n
    exact he.not_ge (hn hi)
  · exact fun hi => hi.exists_gt

theorem diffReal (h : TransitiveZF M) (ha : RealTerm M a) (hb : RealTerm M b) :
    RealTerm M fun v => a v \ b v := by
  have e := (first M k).num h
  exact realAbstraction h (fun v n => n ∈ a v ∧ n ∉ b v)
    ((FilterTest.digit e ha.weaken).and (FilterTest.digit e hb.weaken).neg)

theorem almost_def (h : TransitiveZF M) (ha : RealTerm M a) (hb : RealTerm M b) :
    Definable M (fun v => (a v \ b v).Finite) :=
  (infinite_def h (diffReal h ha hb)).neg.congr fun _ _ => not_not

end Idempotent_Ultrafilters.Universe
