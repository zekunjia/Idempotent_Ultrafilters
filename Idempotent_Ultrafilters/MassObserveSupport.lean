module

public import Idempotent_Ultrafilters.MassObserveRank
public import Idempotent_Ultrafilters.MassRelocateAnswer

/-! # Finite dependencies of translated rows have strictly lower rank -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

variable (d : System N W v R) (g : Member (masks N)) (a : Member d.B)

theorem rows_depend (m i : ℕ) :
    Depends d.stage.X (coords N d.B ∩ leftPart (readAt (readAt a.val m) i))
      (readAt (row N (coords N d.H) a.val m) i) := by
  have h := (Visible.row d a m).event.2.2.1 i
  apply (mem_supported.mp h).2.inter d.model (coords_mem d.model d.labels_mem)
  intro x hx y hy hxy
  rw [row,decodeLine,readAt_graph,decode,ZFSet.mem_sep,ZFSet.mem_sep,hxy]
  exact and_congr_left fun _ => iff_of_true hx hy

theorem moved_depend (m i : ℕ) :
    Depends d.stage.X (earlier N d.B a.val) (readAt (d.moved g a m) i) := by
  intro x hx y hy hxy
  have same (z : V) (hz : z ∈ earlier N d.B a.val) : z ∈ x ↔ z ∈ y := by
    rw [← and_iff_left hz (a := z ∈ x),← ZFSet.mem_inter,hxy,ZFSet.mem_inter,and_iff_left hz]
  have into := turn_into d.model d.universe_mem g.property
  rw [moved,Space.Shift.readAt_act]
  change x ∈ inverse (world N d.H) (turn N d.H g.val) _ ↔
    y ∈ inverse (world N d.H) (turn N d.H g.val) _
  change x ∈ world N d.H at hx
  change y ∈ world N d.H at hy
  rw [mem_inverse,mem_inverse,and_iff_right hx,and_iff_right hy]
  apply d.rows_depend a m i _ (into x hx) _ (into y hy)
  ext z
  simp only [ZFSet.mem_inter]
  apply and_congr_left
  rintro ⟨e,r⟩
  rcases mem_coords.mp e with ⟨n,rfl⟩|⟨b,hb,t,ht,rfl⟩
  · rw [nat_turn,nat_turn,mem_symm,mem_symm,
      same _ (mem_earlier.mpr (.inl ⟨n,rfl⟩))]
  · rw [pair_turn hb (d.sub ht),pair_turn hb (d.sub ht)]
    exact same _ (mem_earlier.mpr (.inr
      ⟨_,mask_xor d.model g.property hb,t,ht,rank_support r,rfl⟩))

theorem moved_support (m i : ℕ) :
    ∃ F, F ⊆ earlier N d.B a.val ∧ FiniteV F ∧
      Depends d.stage.X F (readAt (d.moved g a m) i) := by
  obtain ⟨F,sf,fin,h⟩ := finite_support d.model (coords_mem d.model d.universe_mem)
    ((d.moved_event g a m).2.2.1 i)
  have mf := finiteV_mem d.model fin (fun _ hz => d.model.transitive
    (coords_mem d.model d.universe_mem) (ZFSet.mem_inter.mp (sf hz)).2)
  exact ⟨_,fun _ h => (ZFSet.mem_inter.mp h).2,fin.subset (fun _ h => (ZFSet.mem_inter.mp h).1),
    h.inter d.model mf (d.moved_depend g a m i)⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
