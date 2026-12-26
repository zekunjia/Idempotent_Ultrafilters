module

public import Idempotent_Ultrafilters.MassHeredCoords
public import Idempotent_Ultrafilters.MassAtlas
public import Idempotent_Ultrafilters.MassTrialWindow

/-! # A complete system of rows from a saturated active set -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName

variable {M : Set V} {H W B : V} {w : V → ℝ}

def space (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M)
    (hw : Charge M (world M H) w) : Space M :=
  TrialPattern.space h mh mb hw

theorem rows_exact (h : TransitiveZF M) (hc : InternalChoice M)
    (mh : H ∈ M) (her : ∀ t, t ∈ H ↔ HeredSmall M t) (mb : B ∈ M)
    (hw : Charge M (world M H) w) (full : ∀ t ∈ H, Ready M H B w t → t ∈ B)
    (f : ℕ → V) (mf : omegaGraph f ∈ M) (ef : ∀ i, (space h mh mb hw).Event (f i)) :
    ∃ a ∈ B, ∀ i, row M (coords M H) a i = f i := by
  have mj := coords_mem h mh
  obtain ⟨a,ha,eq⟩ := exists_row h hc mj (hered_coords h hc (fun t => (her t).mp)) mf
    (fun m => ⟨(ef m).2.1,fun i => (mem_supported.mp ((ef m).2.2.1 i)).1⟩)
  refine ⟨a,full a ((her a).mpr ha) ?_,eq⟩
  intro m
  rw [eq]
  exact (ef m).2

/-- Saturation gives exact representatives before passage to the quotient
by null differences. In particular the base bits form one of the rows. -/
theorem realize_atlas (h : TransitiveZF M) (hc : InternalChoice M)
    (mh : H ∈ M) (her : ∀ t, t ∈ H ↔ HeredSmall M t) (mb : B ∈ M) (sub : B ⊆ H)
    (hw : Charge M (world M H) w) (good : Good M H W B w)
    (full : ∀ t ∈ H, Ready M H B w t → t ∈ B) :
    ∃ L : (space h mh mb hw).Atlas, L.labels = B ∧ L.row = row M (coords M H) ∧
      L.yes = (fun a => constant (bit M (coords M H) (ZFSet.pair ∅ a))) ∧
      ∃ z ∈ B, ∀ i, L.row z i = constant (bit M (coords M H) (nat i)) := by
  let d := space h mh mb hw
  have mj := coords_mem h mh
  have onto := rows_exact h hc mh her mb hw full
  have bit_event (a : V) (ha : a ∈ coords M H) (ea : a ∈ coords M B) :
      d.Event (constant (bit M (coords M H) a)) := by
    have act := bit_supported h mj ha ea
    exact ⟨constant_mem h (h.transitive (active_alg h mh mb).family act),
      constant_stream h (active_alg h mh mb) hw act⟩
  have mark (a : V) (ha : a ∈ B) :
      d.Event (constant (bit M (coords M H) (ZFSet.pair ∅ a))) ∧
      ∀ i, d.Event (row M (coords M H) a i) := by
    refine ⟨bit_event _ (pair_coords (empty_mask h) (sub ha)) (pair_coords (empty_mask h) ha),?_⟩
    intro i
    exact ⟨(row_term h (Term.param mj) (Term.param (h.transitive mb ha)) (m := fun _ => i)
      (Term.param (nat_mem_model h i))).closed Fin.elim0 (fun j => Fin.elim0 j),good.2.1 a ha i⟩
  let L : d.Atlas := {
    labels := B
    inside := mb
    row := row M (coords M H)
    yes := fun a => constant (bit M (coords M H) (ZFSet.pair ∅ a))
    row_term := fun ha hi => row_term h (Term.param mj) ha hi
    yes_term := fun ha => constant_term h
      (bit_term h (Term.param mj) ((Term.param h.empty).pair ha h))
    event := mark
    complete := by
      intro f mf ef
      obtain ⟨a,ha,eq⟩ := onto f mf ef
      refine ⟨a,ha,fun i => ?_⟩
      rw [eq]
      exact ⟨Below.refl h hw _,Below.refl h hw _⟩ }
  refine ⟨L,rfl,rfl,rfl,?_⟩
  apply onto (f := fun i => constant (bit M (coords M H) (nat i)))
  · exact omegaGraph_of_term h
      (constant_term h (bit_term h (Term.param mj) ((first M 0).num h)))
  · exact fun i => bit_event _ (nat_coords M H i) (nat_coords M B i)

end Idempotent_Ultrafilters.Universe.Mass
