module

public import Idempotent_Ultrafilters.MassObserveCopies

/-! # A uniform outer-model index for copies of all test digits -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law Law.Orbit

set_option synthInstance.maxSize 512
variable (d : System N W v R)

namespace ListAll

variable {d} (l : d.ListAll)

def locates (n j : ℕ) := ∀ i k, n = Bases.cell i k → l.Copy j i k

theorem total (n : ℕ) : ∃ j, l.locates n j := by
  by_cases e : ∃ i k, n = Bases.cell i k
  · obtain ⟨i,k,rfl⟩ := e
    obtain ⟨j,h⟩ := l.copy_exists i k
    refine ⟨j,fun a b f => ?_⟩
    obtain ⟨rfl,rfl⟩ := Bases.cell_injective f
    exact h
  · exact ⟨0,fun i k t => (e ⟨i,k,t⟩).elim⟩

noncomputable def address := Diagonal.pick l.total

theorem located (i k : ℕ) : l.Copy (l.address (Bases.cell i k)) i k :=
  Diagonal.pick_spec l.total _ i k rfl

set_option maxHeartbeats 1600000 in
theorem index (h : TransitiveZF W) (inc : N ⊆ W) : MapCode W l.address := by
  let a (i : ℕ) := row N (coords N d.H) (l.pos i).val
  have internal : Endomap N (fun u => omegaGraph (row N (coords N d.H) u)) := by
    intro k t ht
    apply Term.graph_by d.model
    exact row_term d.model (Term.param (coords_mem d.model d.universe_mem))
      ht.weaken ((first N k).num d.model)
  have ma : omegaGraph (fun i => omegaGraph (a i)) ∈ W :=
    Endomap.outer_sequence d.model h inc d.labels_mem
      (u := fun u => omegaGraph (row N (coords N d.H) u)) internal (l.available_pos h inc)
      (fun i => (l.pos i).property)
  have b : Diagonal.BinaryTest W l.locates := by
    intro k n j hn hj
    unfold locates Copy
    apply allNat h
    apply allNat h
    have i := ((first W k).num h).lift
    have u := (first W (k+1)).num h
    apply ((hn.lift.lift.eq (numbered h i u)).congr (Q := fun v =>
      n (drop (drop v)) = Bases.cell (num (drop v 0)) (num (v 0))) fun _ _ => nat_inj.eq_iff).imp
    apply allNat h
    have q := (first W (k+2)).num h
    have p := (Diagonal.term h ma hj.lift.lift.lift).readAt q h
    have r := (Diagonal.term h ma i.lift).readAt u.lift h
    simp only [readAt_graph] at p r
    exact p.eq r
  have g : Unary W l.address := Diagonal.least h b l.total
  exact g.graph_mem h

end ListAll

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
