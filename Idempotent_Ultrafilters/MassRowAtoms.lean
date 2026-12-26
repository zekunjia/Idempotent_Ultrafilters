module

public import Idempotent_Ultrafilters.MassRowMerge

/-! # Event and bit interpretations of the two atom types -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

variable (d : System N W v R)

noncomputable def seed (j : ℕ) := constant (bit N (coords N d.H) (nat j))

noncomputable def answer (a : V) := constant (bit N (coords N d.H) (ZFSet.pair ∅ a))

theorem seed_term {k} {i : Env k → ℕ} (hi : Number N i) : Term N fun u => d.seed (i u) :=
  constant_term d.model (bit_term d.model (Term.param (coords_mem d.model d.universe_mem)) hi)

theorem answer_term {k} {a : Env k → V} (ha : Term N a) : Term N fun u => d.answer (a u) :=
  constant_term d.model (bit_term d.model (Term.param (coords_mem d.model d.universe_mem))
    ((Term.param d.model.empty).pair ha d.model))

theorem seed_visible (i : ℕ) : d.Visible (d.seed i) {y | y (.inl i) = true} := by
  refine ⟨d.stage.constant_event (bit_supported d.model (coords_mem d.model d.universe_mem)
    (nat_coords N d.H i) (nat_coords N d.B i)),?_,?_⟩
  · exact (isClopen_discrete {true}).preimage (continuous_apply (.inl i : Coord d.B))
  · intro j x hx
    change x ∈ internalPower N (coords N d.H) at hx
    simp only [seed,mem_ofPred_eq,read,decide_eq_true_eq,readAt_constant,mem_bit,hx,true_and]

theorem answer_visible (a : Member d.B) :
    d.Visible (d.answer a.val) {y | y (.inr (a,none)) = true} := by
  refine ⟨d.stage.constant_event (bit_supported d.model (coords_mem d.model d.universe_mem)
    (pair_coords (empty_mask d.model) (d.sub a.property))
    (pair_coords (empty_mask d.model) a.property)),?_,?_⟩
  · exact (isClopen_discrete {true}).preimage
      (continuous_apply (.inr (a,none) : Coord d.B))
  · intro j x hx
    change x ∈ internalPower N (coords N d.H) at hx
    simp only [answer,mem_ofPred_eq,read,decide_eq_true_eq,readAt_constant,mem_bit,hx,true_and]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
