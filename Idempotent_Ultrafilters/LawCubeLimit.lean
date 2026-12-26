module

public import Idempotent_Ultrafilters.LawSuccessor
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Compactness for probability laws on arbitrary binary cubes

The measurable space is the product sigma algebra, not the Borel sigma
algebra of the possibly nonmetrizable product. All clopen sets depend
on finitely many coordinates. Finite projections of a family of laws
have ultrafilter limits, and their consistency gives a probability
measure by Kolmogorov extension.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Idempotent_Ultrafilters.Law.Cube

variable {O ι : Type*}

theorem cylinder_clopen {B : Set (O → Bool)}
    (hb : B ∈ measurableCylinders (fun _ : O => Bool)) : IsClopen B := by
  obtain ⟨J,S,_,rfl⟩ := (mem_measurableCylinders _).mp hb
  have hc : Continuous (J.restrict (π := fun _ : O => Bool)) :=
    continuous_pi fun i => continuous_apply i.val
  exact (isClopen_discrete S).preimage hc

theorem clopen_cylinder {B : Set (O → Bool)} (hb : IsClopen B) :
    B ∈ measurableCylinders (fun _ : O => Bool) := by
  let U := fun i : O => {z : (O → Bool) × (O → Bool) | z.1 i ≠ z.2 i}
  have ho (i : O) : IsOpen (U i) :=
    isOpen_ne_fun ((continuous_apply i).comp continuous_fst)
      ((continuous_apply i).comp continuous_snd)
  have cover : B ×ˢ Bᶜ ⊆ ⋃ i, U i := by
    intro z hz
    by_contra hn
    have e : z.1 = z.2 := by
      funext i
      by_contra h
      exact hn (mem_iUnion.mpr ⟨i,h⟩)
    exact hz.2 (e ▸ hz.1)
  have hc := hb.1.isCompact.prod hb.2.isClosed_compl.isCompact
  obtain ⟨J,hJ⟩ := hc.elim_finite_subcover U ho cover
  refine (mem_measurableCylinders _).mpr ⟨J,J.restrict '' B, Set.to_countable _ |>.measurableSet, ?_⟩
  ext x
  constructor
  · exact fun hx => ⟨x,hx,rfl⟩
  · rintro ⟨y,hy,e⟩
    by_contra hx
    obtain ⟨i,hg⟩ := mem_iUnion.mp (hJ (show (y,x) ∈ B ×ˢ Bᶜ from ⟨hy,hx⟩))
    obtain ⟨hi,hne⟩ := mem_iUnion.mp hg
    exact hne (congrFun e ⟨i,hi⟩)

theorem measurable {B : Set (O → Bool)} (hb : IsClopen B) : MeasurableSet B :=
  MeasurableSet.of_mem_measurableCylinders (clopen_cylinder hb)

theorem ext {μ ν : ProbabilityMeasure (O → Bool)}
    (h : ∀ B, IsClopen B → (μ : Measure (O → Bool)) B = (ν : Measure (O → Bool)) B) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  exact ext_of_generate_finite (measurableCylinders (fun _ : O => Bool))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    (fun _ hb => h _ (cylinder_clopen hb)) (by simp)

theorem map_map {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hg : Measurable g) (hf : Measurable f) : (μ.map f).map g = μ.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_map hg hf

theorem limit (W : Ultrafilter ι) (P : ι → ProbabilityMeasure (O → Bool)) :
    ∃ π : ProbabilityMeasure (O → Bool), ∀ B, IsClopen B →
      Tendsto (fun i => (P i : Measure (O → Bool)) B) W
        (𝓝 ((π : Measure (O → Bool)) B)) := by
  let Q (J : Finset O) (i : ι) := (P i).map J.restrict
  have hl (J : Finset O) : ∃ p, Tendsto (Q J) W (𝓝 p) := by
    obtain ⟨p,_,hp⟩ := isCompact_univ.ultrafilter_le_nhds' (W.map (Q J)) univ_mem
    exact ⟨p,hp⟩
  choose p hp using hl
  let M (J : Finset O) := (p J : Measure (↥J → Bool))
  have projective : IsProjectiveMeasureFamily (α := fun _ : O => Bool) M := by
    intro I J hji
    let f := Finset.restrict₂ (π := fun _ : O => Bool) hji
    have hf : Continuous f := continuous_of_discreteTopology
    have he (i : ι) : (Q I i).map f = Q J i := by
      exact map_map (P i) (Finset.measurable_restrict₂ hji) I.measurable_restrict
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hp I) hf
    have e : p J = (p I).map f := tendsto_nhds_unique (hp J)
      (ht.congr' (Eventually.of_forall he))
    exact congrArg ProbabilityMeasure.toMeasure e
  let π := projectiveLimit (α := fun _ : O => Bool) M projective
  have hπ : IsProjectiveLimit (α := fun _ : O => Bool) π M :=
    isProjectiveLimit_projectiveLimit projective
  refine ⟨⟨π, inferInstance⟩, fun B hb => ?_⟩
  obtain ⟨J,S,hS,rfl⟩ := (mem_measurableCylinders _).mp (clopen_cylinder hb)
  have hf : M J (frontier S) = 0 := by
    rw [isClopen_iff_frontier_eq_empty.mp (isClopen_discrete S), measure_empty]
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (hp J) hf
  change Tendsto _ _ (𝓝 (π (cylinder J S)))
  rw [hπ.measure_cylinder J hS]
  exact h.congr' (Eventually.of_forall fun i =>
    (P i).map_apply' J.measurable_restrict.aemeasurable hS)

end Idempotent_Ultrafilters.Law.Cube
