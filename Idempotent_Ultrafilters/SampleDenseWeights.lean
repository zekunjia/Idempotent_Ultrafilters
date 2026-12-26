module

public import Idempotent_Ultrafilters.SampleGeneric
public import Idempotent_Ultrafilters.SampleFacts
public import Idempotent_Ultrafilters.SetFinite
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Recovering antichain weights from internal finite-cover comparisons

The downward saturation of a coded maximal antichain is a coded dense
set. A finite part of it is carried by a finite part of the original
antichain, up to a null set. Repeated choices of the same upper
condition are counted only once. No external countability is required.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName MeasureTheory Set Filter
open scoped ENNReal Topology

variable {B : Set V} {I : Type} [Preorder I] {S : Site B I}
  {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} {E : I → Set Λ}

private theorem finite_refinement_bound (order : ∀ p q : I, p ≤ q → E p ≤ᵐ[μ] E q)
    {P A : Set I} (hp : P.Finite) (refine : ∀ p ∈ P, ∃ q ∈ A, p ≤ q) :
    μ (⋃ p ∈ P, E p) ≤ ∑' q : A, μ (E q.val) := by
  have lift (p : P) : ∃ q : A, p.val ≤ q.val := by
    obtain ⟨q,hq,le⟩ := refine p.val p.property
    exact ⟨⟨q,hq⟩,le⟩
  choose g hg using lift
  let : Countable P := hp.countable.to_subtype
  have le : (⋃ p ∈ P, E p) ≤ᵐ[μ] ⋃ q ∈ range g, E q.val := by
    have all : ∀ᵐ s ∂μ, ∀ p : P, s ∈ E p.val → s ∈ E (g p).val :=
      ae_all_iff.mpr fun p => order _ _ (hg p)
    filter_upwards [all] with s hs
    intro hit
    obtain ⟨p,hp',e⟩ := mem_iUnion₂.mp hit
    let r : P := ⟨p,hp'⟩
    exact mem_iUnion₂.mpr ⟨g r,mem_range_self _,hs r e⟩
  exact (measure_mono_ae le).trans
    ((measure_biUnion_le μ (countable_range g) (fun q : A => E q.val)).trans
      (tsum_comp_le_tsum_of_injective Subtype.val_injective (fun q : A => μ (E q.val))))

theorem FullWeights.of_dense [IsProbabilityMeasure μ] (h : TransitiveZF B)
    (measurable : ∀ p, NullMeasurableSet (E p) μ)
    (order : ∀ p q : I, p ≤ q → E p ≤ᵐ[μ] E q)
    (disjoint : ∀ p q : I, ¬ Together p q → AEDisjoint μ (E p) (E q))
    (cover : ∀ D ∈ B, D ⊆ S.carrier → Dense {p | S.code p ∈ D} →
      ∀ n : ℕ, ∃ X : V, X ⊆ D ∧ FiniteV X ∧
        μ (⋃ p ∈ {p | S.code p ∈ X}, E p)ᶜ < 1 / 2 ^ (n+3)) :
    S.FullWeights μ E := by
  refine ⟨measurable,order,disjoint,?_⟩
  intro A ha
  obtain ⟨t,ht,et⟩ := ha.coded
  have den : Dense {p | S.code p ∈ S.down t} := by
    intro p
    obtain ⟨q,hq,r,rp,rq⟩ := ha.cover p
    exact ⟨r,(S.code_down t r).mpr ⟨q,rq,(et q).mp hq⟩,rp⟩
  have sub : S.down t ⊆ S.carrier := fun _ hx => (ZFSet.mem_sep.mp hx).1
  have lim : Tendsto (fun n : ℕ => (1 : ℝ≥0∞) / 2 ^ (n+3)) atTop (𝓝 0) := by
    simp only [one_div,ENNReal.inv_pow]
    exact (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.one_half_lt_one).comp
      (tendsto_add_atTop_nat 3)
  apply tsub_eq_zero_iff_le.mp
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto lim
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨X,sx,fx,small⟩ := cover _ (S.down_mem h ht) sub den n
  let P := {p : I | S.code p ∈ X}
  have hp : P.Finite := Set.Finite.preimage S.inj.injOn fx
  have refine (p) (ep : p ∈ P) : ∃ q ∈ A, p ≤ q := by
    obtain ⟨q,pq,hq⟩ := (S.code_down t p).mp (sx ep)
    exact ⟨q,(et q).mpr hq,pq⟩
  have measurableUnion : NullMeasurableSet (⋃ p ∈ P, E p) μ :=
    NullMeasurableSet.biUnion hp.countable (fun p _ => measurable p)
  apply (tsub_le_tsub_left (finite_refinement_bound order hp refine) 1).trans
  rw [← prob_compl_eq_one_sub₀ measurableUnion]
  exact small.le

end Idempotent_Ultrafilters.Universe.Site
