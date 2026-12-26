module

public import Idempotent_Ultrafilters.MassRowSelector

/-! # Selected joins and exact row names for internal sequences -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

variable {d : System N W v R} {s t : V} {A C : Set (Sheet d.B)}

set_option synthInstance.maxSize 512

theorem Meaning.merge {P : ℕ → Set (Sheet d.B)} (mt : t ∈ N)
    (h : ∀ i, d.Meaning (readAt t i) (P i)) : d.Meaning (d.merge t) (⋃ i, P i) := by
  have e := d.merge_least mt
  obtain ⟨Q,q⟩ := d.visible e.1
  obtain ⟨z,mz,bz⟩ := Meaning.iUnion mt h
  have b : Below d.w (d.merge t) z := by
    apply e.2.2 _ mz.event
    intro s hs
    obtain ⟨j,rfl⟩ := (ZFSet.mem_sep.mp hs).2
    exact bz j
  have a (j) : P j ≤ᵐ[d.law.toMeasure] Q :=
    (h j).below q.meaning (e.2.1 _ (ZFSet.mem_sep.mpr
      ⟨(d.mem_events _).mpr (h j).event,j,rfl⟩))
  apply q.meaning.congr
  refine eventuallySubset_antisymm_iff.mpr ⟨q.meaning.below mz b,?_⟩
  filter_upwards [ae_all_iff.mpr a] with y hy
  intro ey
  obtain ⟨j,ej⟩ := mem_iUnion.mp ey
  exact hy j ej

variable (d)

noncomputable def names (x : V) : V :=
  ZFSet.sep (fun a => ∀ m, row N (coords N d.H) a m = readAt x m) d.B

noncomputable def name (x : V) := d.chooseIn d.labels_mem (d.names x)

theorem names_term {k} {x : Env k → V} (hx : Term N x) : Term N fun u => d.names (x u) := by
  apply (Term.param d.labels_mem).comprehend d.model
  apply allNat d.model
  have i := (first N (k+1)).num d.model
  exact (row_term d.model (Term.param (coords_mem d.model d.universe_mem))
    (first N k).weaken i).eq (hx.weaken.weaken.readAt i d.model)

theorem name_term {k} {x : Env k → V} (hx : Term N x) : Term N fun u => d.name (x u) :=
  d.chooseIn_term d.labels_mem (d.names_term hx)

theorem name_good (mt : t ∈ N) (e : ∀ m, d.stage.Event (readAt t m)) :
    d.name t ∈ d.B ∧ ∀ m, row N (coords N d.H) (d.name t) m = readAt t m := by
  have mn := (d.names_term (Term.param mt)).closed Fin.elim0 (fun i => Fin.elim0 i)
  have seq : omegaGraph (readAt t) ∈ N :=
    omegaGraph_of_term d.model ((Term.param mt).readAt ((first N 0).num d.model) d.model)
  obtain ⟨a,b,r⟩ := rows_exact d.model d.choice d.universe_mem d.hered d.labels_mem
    d.charge d.full _ seq e
  exact ZFSet.mem_sep.mp (d.chooseIn_mem d.labels_mem mn
    (fun _ h => (ZFSet.mem_sep.mp h).1) ⟨a,ZFSet.mem_sep.mpr ⟨b,r⟩⟩)

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
