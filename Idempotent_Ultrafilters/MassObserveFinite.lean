module

public import Idempotent_Ultrafilters.MassRelocateAnswer

/-! # Reading finite cylinder observations through a measurable projection -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Law

set_option synthInstance.maxSize 512

variable {d : System N W v R} {F A : V} {f : Sheet d.B → Sample}

/-- The restriction map fires on a finite pattern if some world in
the cylinder exhibits that pattern. This definition applies off the
support of the projected law as well. -/
def patterns (A F : V) : Set (Member F → Bool) :=
  {p | ∃ x ∈ A, ∀ j : Member F, p j = true ↔ j.val ∈ x}

theorem pattern_visible (ma : A ∈ d.stage.C) (fin : FiniteV F)
    (dep : Depends d.stage.X F A) (t : Member F → Set (Sheet d.B))
    (ht : ∀ j, d.Visible (constant (bit N (coords N d.H) j.val)) (t j)) :
    d.Visible (constant A)
      {y | (fun j => Decidable.decide (y ∈ t j)) ∈ patterns A F} := by
  have : Finite (Member F) := fin.to_subtype
  refine ⟨d.stage.constant_event ma,?_,?_⟩
  · have ct : Continuous fun y => fun j => Decidable.decide (y ∈ t j) := by
      apply continuous_pi
      intro j
      have a := (ht j).clopen
      rw [continuous_bool_rng true]
      simpa [Set.preimage] using a
    exact (isClopen_discrete (patterns A F)).preimage ct
  intro i x hx
  have b (j : Member F) : Decidable.decide (read N d.H d.B i x ∈ t j) = true ↔ j.val ∈ x := by
    rw [decide_eq_true_eq,(ht j).readout i x hx,readAt_constant,mem_bit,and_iff_right hx]
  rw [readAt_constant]
  constructor
  · rintro ⟨z,hz,h⟩
    refine (dep z (d.stage.alg.sub _ ma hz) x hx ?_).mp hz
    ext a
    rw [ZFSet.mem_inter,ZFSet.mem_inter]
    exact and_congr_left fun ha => (h ⟨a,ha⟩).symm.trans (b ⟨a,ha⟩)
  · exact fun h => ⟨x,h,b⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
