module

public import Idempotent_Ultrafilters.UniverseEncoding

/-!
# Countable arrays of reals in transitive models

A graph of reals indexed by ω and its single packed real code determine
each other internally. Consequently two transitive models sharing their
reals also share all of their sequences of reals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

theorem omegaReal (h : TransitiveZF M) {s : ℕ → Set ℕ}
    (hs : omegaGraph (fun i => real (s i)) ∈ M)
    {k : ℕ} {a : Env k → ℕ} (ha : Number M a) : RealTerm M (fun v => s (a v)) := by
  apply Term.of_graph
  · intro v _
    exact pair_value_mem h hs ((pair_mem_omegaGraph (i := a v)).mpr rfl)
  apply ((ha.lift.pair (first M k) h).mem (Term.param hs)).congr
  intro v _
  rw [pair_mem_omegaGraph]
  exact eq_comm

theorem array_pack (h : TransitiveZF M) {s : ℕ → Set ℕ}
    (hs : omegaGraph (fun i => real (s i)) ∈ M) : Bases.pack s ∈ reals M := by
  have hd : Definable M fun v : Env 1 =>
      ∃ i j, num (v 0) = Bases.cell i j ∧ j ∈ s i := by
    apply exNat h
    apply exNat h
    have n := ((first M 0).num h).lift.lift
    have i := ((first M 1).num h).lift
    have j := (first M 2).num h
    have e := (n.eq (numbered h i j)).congr
      (Q := fun v => num (drop (drop v) 0) =
        Bases.cell (num (drop v 0)) (num (v 0))) fun _ _ => nat_inj.eq_iff
    exact e.and (FilterTest.digit j (omegaReal h hs i))
  exact (realAbstraction h (fun _ : Env 0 => fun n =>
    ∃ i j, n = Bases.cell i j ∧ j ∈ s i) hd).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem array_row (h : TransitiveZF M) {X : Set ℕ} (hx : X ∈ reals M)
    {k : ℕ} {a : Env k → ℕ} (ha : Number M a) :
    RealTerm M (fun v => Bases.row X (a v)) := by
  have hr : RealTerm M (fun _ : Env (k+1) => X) := Term.param hx
  exact realAbstraction h (fun v j => Bases.cell (a v) j ∈ X)
    (FilterTest.digit (numbered h ha.lift ((first M k).num h)) hr)

theorem array_graph_iff (h : TransitiveZF M) (s : ℕ → Set ℕ) :
    omegaGraph (fun i => real (s i)) ∈ M ↔ Bases.pack s ∈ reals M := by
  refine ⟨array_pack h,fun hx => ?_⟩
  have d := array_row h hx ((first M 0).num h)
  obtain ⟨g,hm,he⟩ := d.graph_mem h h.infinity
  convert hm using 1
  ext z
  rw [mem_omegaGraph,he]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨nat i,nat_mem_omega _,by simp⟩
  · rintro ⟨x,hx',heq⟩
    obtain ⟨i,rfl⟩ := mem_omega.mp hx'
    exact ⟨i,by simpa only [num_nat,Bases.row_pack] using heq⟩

theorem arrays_iff (hM : TransitiveZF M) (hN : TransitiveZF N)
    (he : reals M = reals N) (s : ℕ → Set ℕ) :
    omegaGraph (fun i => real (s i)) ∈ M ↔ omegaGraph (fun i => real (s i)) ∈ N := by
  rw [array_graph_iff hM,array_graph_iff hN,he]

end Idempotent_Ultrafilters.Universe
