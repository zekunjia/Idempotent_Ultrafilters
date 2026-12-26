module

public import Idempotent_Ultrafilters.MassCircuitMatch
public import Idempotent_Ultrafilters.TermOrder
public import Idempotent_Ultrafilters.LawExtraListing

/-! # Countable Boolean syntax for all Borel tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law Law.Orbit

inductive Tree (α : Type) where
  | zero
  | bit (w : Word)
  | ask (a : α)
  | nor (f : ℕ → Tree α)

namespace Tree

variable {α : Type}

def holds (u : Word → Bool) (v : α → Bool) : Tree α → Prop
  | .zero => False
  | .bit w => u w = true
  | .ask a => v a = true
  | .nor f => ¬ ∃ i, holds u v (f i)

@[instance_reducible] def represented : MeasurableSpace Sample where
  MeasurableSet' s := ∃ t : Tree ℕ, ∀ z : Sample, holds z.1 z.2 t ↔ z ∈ s
  measurableSet_empty := ⟨.zero,fun _ => Iff.rfl⟩
  measurableSet_compl := by
    rintro s ⟨t,h⟩
    exact ⟨.nor (fun _ => t),fun z => by simp [holds,h]⟩
  measurableSet_iUnion := by
    intro f hf
    choose t e using hf
    exact ⟨.nor (fun _ => .nor t),fun z => by simp [holds,e]⟩

theorem complete : @Measurable Sample Sample represented inferInstance id := by
  let _ : MeasurableSpace Sample := represented
  have a : @Measurable Sample (Word → Bool) represented inferInstance Prod.fst := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_to_bool
    exact ⟨.bit i,fun _ => Iff.rfl⟩
  have b : @Measurable Sample (ℕ → Bool) represented inferInstance Prod.snd := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_to_bool
    exact ⟨.ask i,fun _ => Iff.rfl⟩
  exact a.prodMk b

theorem for_test (t : Law.Term) (m : ℕ) :
    ∃ q : Tree ℕ, ∀ z : Sample, holds z.1 z.2 q ↔ t.test (z,m) = true := by
  have e : Measurable (fun z : Sample => t.test (z,m)) :=
    t.measurable_test.comp (measurable_id.prodMk measurable_const)
  exact complete (e (measurableSet_singleton true))

end Tree

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
