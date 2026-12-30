module

public import Idempotent_Ultrafilters.FefermanCohen

/-!
# The finite-stage real model

In the extension by the full binary matrix, take the union of the real
domains of the finite-row subextensions. Use the union itself as a seed,
*not* the sequence of stages or the set of the individual Cohen reals.
The ground assumption `M = L` is used only for the lower inclusion.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse

variable {M : Set V} {G : Set (P rows)} {a x : V}

theorem stage_mem (h : TransitiveZF M) (fa : FiniteV a) (sa : a ⊆ rows) : a ∈ M :=
  finiteV_mem h fa fun _ hz => h.transitive (rows_mem h) (sa hz)

noncomputable def stage (h : TransitiveZF M) (G : Set (P rows)) (fa : FiniteV a) (sa : a ⊆ rows) :=
  (site h (stage_mem h fa sa)).ext (trace a G)

noncomputable def seed (h : TransitiveZF M) (G : Set (P rows)) :=
  family {r | ∃ a : V, ∃ fa : FiniteV a, ∃ sa : a ⊆ rows, r ∈ reals (stage h G fa sa)}

theorem mem_seed (h : TransitiveZF M) :
    x ∈ seed h G ↔ x ⊆ ZFSet.omega ∧
      ∃ a : V, ∃ fa : FiniteV a, ∃ sa : a ⊆ rows, x ∈ stage h G fa sa := by
  rw [seed,mem_family_iff]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨real_subset_omega u,hu⟩
  · rintro ⟨hx,ha⟩
    obtain ⟨u,rfl⟩ := subset_omega_iff.mp hx
    exact ⟨u,ha,rfl⟩

theorem stage_generic (h : TransitiveZF M) (hg : (cohen h).GroundGeneric G)
    (fa : FiniteV a) (sa : a ⊆ rows) :
    (site h (stage_mem h fa sa)).GroundGeneric (trace a G) :=
  trace_generic h (rows_mem h) (stage_mem h fa sa) sa hg

theorem stage_zf (h : TransitiveZF M) (hg : (cohen h).GroundGeneric G)
    (fa : FiniteV a) (sa : a ⊆ rows) : TransitiveZF (stage h G fa sa) :=
  (site h (stage_mem h fa sa)).generic_extension h (stage_generic h hg fa sa)

theorem stage_sub (h : TransitiveZF M) (hg : (cohen h).GroundGeneric G)
    (fa : FiniteV a) (sa : a ⊆ rows) : stage h G fa sa ⊆ (cohen h).ext G :=
  trace_subset h (rows_mem h) (stage_mem h fa sa) hg

theorem seed_transitive (h : TransitiveZF M) (hg : (cohen h).GroundGeneric G) :
    (seed h G).IsTransitive := by
  intro x hx y hy
  obtain ⟨sx,a,fa,sa,mx⟩ := (mem_seed h).mp hx
  exact (mem_seed h).mpr ⟨omega_ordinal.subset_of_mem (sx hy),
    a,fa,sa,(stage_zf h hg fa sa).transitive mx hy⟩

/-- The full extension sees the union of real domains as one set.
All possible reading tables have a single ground bound. -/
theorem seed_mem (h : TransitiveZF M) (hg : (cohen h).GroundGeneric G) :
    seed h G ∈ (cohen h).ext G := by
  let S := cohen h
  let W := S.ext G
  have hw := S.generic_extension h hg
  have sub := S.includes h hg.1
  obtain ⟨T,mt,ht⟩ := tables h S.inside
  have test : Definable W fun v : Env 1 =>
      ∃ a ∈ internalPower M rows, FiniteV a ∧ atStage (S.labels G) T a (v 0) := by
    apply Tower.bex hw (Term.param (sub (internalPower_mem h (rows_mem h))))
    exact (finiteV_def hw (first W 1)).and
      (atStage_def hw (S.generic_mem h hg.1) (sub mt) (first W 1) (first W 0).weaken)
  obtain ⟨R,mr,er⟩ := test.separate hw (reals_mem hw)
  suffices R = seed h G by rwa [← this]
  apply ZFSet.ext
  intro x
  rw [er,mem_internal_power,mem_seed]
  constructor
  · rintro ⟨⟨_,sx⟩,a,ha,fa,read⟩
    obtain ⟨ma,sa⟩ := mem_internalPower.mp ha
    exact ⟨sx,a,fa,sa,(atStage_iff h (rows_mem h) hg ht ma sa sx).mp read⟩
  · rintro ⟨sx,a,fa,sa,mx⟩
    have ma := stage_mem h fa sa
    exact ⟨⟨stage_sub h hg fa sa mx,sx⟩,a,mem_internalPower.mpr ⟨ma,sa⟩,fa,
      (atStage_iff h (rows_mem h) hg ht ma sa sx).mpr mx⟩

/-- The constructible hierarchy relative to the finite-stage real domain. -/
noncomputable def model (h : TransitiveZF M) (G : Set (P rows)) :=
  RelativeL.build ((cohen h).ext G) (seed h G)

theorem zf (h : TransitiveZF M) (hg : (cohen h).GroundGeneric G) :
    TransitiveZF (model h G) :=
  RelativeL.build_zf ((cohen h).generic_extension h hg) (seed_mem h hg) (seed_transitive h hg)

theorem upper (h : TransitiveZF M) (hg : (cohen h).GroundGeneric G) :
    model h G ⊆ (cohen h).ext G :=
  RelativeL.build_sub ((cohen h).generic_extension h hg) (seed_mem h hg)

theorem lower (h : TransitiveZF M) (hg : (cohen h).GroundGeneric G)
    (hl : M = RelativeL.build M ∅) : M ⊆ model h G := by
  refine Set.Subset.trans (show M ⊆ RelativeL.build M ∅ from hl.le) ?_
  exact RelativeL.minimal (zf h hg) (zf h hg).empty fun a ma oa =>
    RelativeL.ordinals ((cohen h).generic_extension h hg) (seed_transitive h hg)
      ((cohen h).includes h hg.1 ma) oa

theorem finite_real (h : TransitiveZF M) (hg : (cohen h).GroundGeneric G)
    (fa : FiniteV a) (sa : a ⊆ rows) : reals (stage h G fa sa) ⊆ reals (model h G) := by
  intro r hr
  have inside : seed h G ∈ model h G :=
    RelativeL.seed_inside ((cohen h).generic_extension h hg) _
  exact (zf h hg).transitive inside ((mem_seed h).mpr ⟨real_subset_omega r,a,fa,sa,hr⟩)

end Idempotent_Ultrafilters.Universe.Feferman
