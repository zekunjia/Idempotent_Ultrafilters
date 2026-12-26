module

public import Idempotent_Ultrafilters.MassRelocate

/-! # Translated and recoded answers agree modulo null events -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

variable (d : System N W v R) (g : Member (masks N)) (a : Member d.B)

theorem forced_bit (hv : Set.univ ∈ v) {D : V} (md : D ∈ N)
    (bad : ∀ x ∈ world N d.H, (ZFSet.pair g.val a.val ∈ x ↔
      ZFSet.pair ∅ (d.relocate g a).val ∈ x) → x ∉ D) : d.w D = 0 := by
  let b := d.relocate g a
  have sub : ∀ z ∈ ({a.val,b.val} : Finset V), z ∈ d.B := by
    simp [a.property,b.property]
  obtain ⟨F,fin,inc,both⟩ := double_labels d.model d.labels_mem g.property _ sub
  have z := d.valid.2.2 _ fin inc _ (mem_family.mpr hv) 0
  apply le_antisymm _ (d.charge.bounded _ md).1
  by_contra! h
  obtain ⟨n,t⟩ := z _ h
  obtain ⟨i,hi⟩ := t.exists
  have mi := d.model.transitive d.stage.alg.family (trial_active d.model d.universe_mem
    d.labels_mem d.sub d.valid.2.1 fin inc (real Set.univ) 0 n i)
  have p := d.charge.add _ mi _ md (by
    intro x hx
    obtain ⟨ex,m,_,_,_,ok⟩ := mem_trial.mp hx
    have u := ok _ (both _ (Finset.mem_insert_self _ _)).2
    have r := ok _ (both _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
    rw [Equation,leftPart_pair,rightPart_pair] at u
    rw [Equation,leftPart_pair,rightPart_pair,turn_empty ex] at r
    exact bad x ex (u.trans (((d.mem_relocated g a ex m i).symm).trans r.symm)))
  have l := (d.charge.bounded _ (Reflection.union_mem d.model mi md)).2
  rw [p] at l
  linarith

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
