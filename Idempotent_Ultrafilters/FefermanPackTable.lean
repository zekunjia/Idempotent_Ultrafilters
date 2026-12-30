module

public import Idempotent_Ultrafilters.FefermanPackGround
public import Idempotent_Ultrafilters.FefermanLabelAllowed

/-! # Reading a transported table with a fixed finite part -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman.Pack

open ForcingName Collapse

/-- Retain the prescribed entries from f and supply the others through
the coordinate chart. This table is a ground object. -/
theorem convert {M : Set V} {a t f : V} {ρ : ℕ × ℕ → ℕ × ℕ}
    (h : TransitiveZF M) (ma : a ∈ M) (mt : t ∈ M) (mf : f ∈ M) (int : Chart M ρ) :
    ∃ s ∈ M, ∀ p ∈ (cohen h).carrier, ∀ m : ℕ, ZFSet.pair p (nat m) ∈ s ↔
      ∃ q ∈ (cohen h).carrier, (∀ z ∈ q, Row a z) ∧ ZFSet.pair q (nat m) ∈ t ∧
        ∀ z ∈ q, z ∈ f ∨ Chart.send ρ p z := by
  let S := cohen h
  let Q (p i : V) := ∃ q ∈ S.carrier, (∀ z ∈ q, Row a z) ∧ ZFSet.pair q i ∈ t ∧
    ∀ z ∈ q, z ∈ f ∨ Chart.send ρ p z
  have d : Definable M fun v : Env 2 => Q (v 0) (v 1) := by
    apply Tower.bex h (Term.param S.inside)
    have q := first M 2
    apply Definable.and
    · apply Tower.ball h q
      exact row_def h ma (first M 3)
    apply ((Term.param mt).relation q (first M 0).weaken.weaken h).and
    apply Tower.ball h q
    exact ((first M 3).mem (Term.param mf)).or
      (Chart.send_def h int (first M 1).weaken.weaken (first M 3))
  obtain ⟨s,ms,e⟩ := relation_set h S.inside h.infinity d
  refine ⟨s,ms,fun p hp m => ?_⟩
  rw [e]
  constructor
  · rintro ⟨_,_,_,_,r,eq⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact r
  · exact fun r => ⟨p,hp,_,nat_mem_omega m,r,rfl⟩

end Idempotent_Ultrafilters.Universe.Feferman.Pack
