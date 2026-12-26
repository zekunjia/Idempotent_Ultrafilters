module

public import Idempotent_Ultrafilters.MassRelocateNull

/-! # Reading translated bit events on the ordinary answer sheet -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

variable (d : System N W v R) (g : Member (masks N)) (a : Member d.B)

set_option synthInstance.maxSize 512

theorem shifted_answer (hv : Set.univ ∈ v) :
    d.Meaning (constant (bit N (coords N d.H) (ZFSet.pair g.val a.val)))
      {y | y (.inr (d.relocate g a,none)) = true} := by
  let A := bit N (coords N d.H) (ZFSet.pair g.val a.val)
  let C := bit N (coords N d.H) (ZFSet.pair ∅ (d.relocate g a).val)
  have ea : A ∈ d.stage.C := bit_supported d.model (coords_mem d.model d.universe_mem)
    (pair_coords g.property (d.sub a.property)) (pair_coords g.property a.property)
  have ec : C ∈ d.stage.C := bit_supported d.model (coords_mem d.model d.universe_mem)
    (pair_coords (empty_mask d.model) (d.sub (d.relocate g a).property))
    (pair_coords (empty_mask d.model) (d.relocate g a).property)
  have zero (U V : V) (u : U ∈ d.stage.C) (v' : V ∈ d.stage.C)
      (e : ∀ x ∈ world N d.H, (ZFSet.pair g.val a.val ∈ x ↔
        ZFSet.pair ∅ (d.relocate g a).val ∈ x) → (x ∈ U ↔ x ∈ V)) :
      Below d.w (constant U) (constant V) := by
    have w := d.forced_bit g a hv
      (d.model.transitive d.stage.alg.family (d.stage.alg.diff _ u _ v'))
      (fun x hx h p => (ZFSet.mem_sdiff.mp p).2 ((e x hx h).mp (ZFSet.mem_sdiff.mp p).1))
    simp only [Below,readAt_constant,w]
    exact tendsto_const_nhds
  have same : ∀ x ∈ world N d.H, (ZFSet.pair g.val a.val ∈ x ↔
      ZFSet.pair ∅ (d.relocate g a).val ∈ x) → (x ∈ A ↔ x ∈ C) :=
    fun _ _ e => mem_bit.trans ((and_congr_right fun _ => e).trans mem_bit.symm)
  obtain ⟨_,b⟩ := d.visible (d.stage.constant_event ea)
  have h := (d.answer_visible (d.relocate g a)).meaning
  exact b.meaning.congr (eventuallySubset_antisymm_iff.mpr
    ⟨b.meaning.below h (zero A C ea ec same),
      h.below b.meaning (zero C A ec ea fun _ hx e => (same _ hx e).symm)⟩)

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
