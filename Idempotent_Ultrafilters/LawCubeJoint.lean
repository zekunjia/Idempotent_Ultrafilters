module

public import Idempotent_Ultrafilters.LawCubeLimit

/-!
# Joint cube laws with fixed marginal and symmetries

Combining two arbitrary coordinate sets into a sum does not change
the product sigma algebra or the clopen events. Thus finite-coordinate
limits preserve both projection to the original block and invariance
under each continuous measurable change of variables.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace Idempotent_Ultrafilters.Law.Cube

variable {O G ι : Type*}

abbrev Pair (O G : Type*) := (O → Bool) × (G → Bool)

def pack (z : Pair O G) : O ⊕ G → Bool := Sum.elim z.1 z.2

def unpack (x : O ⊕ G → Bool) : Pair O G := (x ∘ Sum.inl, x ∘ Sum.inr)

theorem pack_continuous : Continuous (pack (O := O) (G := G)) := by
  apply continuous_pi
  rintro (i|j)
  · exact (continuous_apply i).comp continuous_fst
  · exact (continuous_apply j).comp continuous_snd

theorem pack_measurable : Measurable (pack (O := O) (G := G)) := by
  apply Measurable.of_eval
  rintro (i|j)
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

theorem unpack_continuous : Continuous (unpack (O := O) (G := G)) :=
  (continuous_pi fun i => continuous_apply (Sum.inl i)).prodMk
    (continuous_pi fun j => continuous_apply (Sum.inr j))

theorem unpack_measurable : Measurable (unpack (O := O) (G := G)) :=
  (Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i)).prodMk
    (Measurable.of_eval fun j => measurable_pi_apply (Sum.inr j))

theorem measurable_pair {K : Set (Pair O G)} (hk : IsClopen K) : MeasurableSet K :=
  pack_measurable (measurable (hk.preimage unpack_continuous))

theorem unpack_map (π : ProbabilityMeasure (Pair O G)) : (π.map pack).map unpack = π := by
  rw [map_map π unpack_measurable pack_measurable]
  exact ProbabilityMeasure.toMeasure_injective Measure.map_id

theorem pair_ext {π μ : ProbabilityMeasure (Pair O G)}
    (h : ∀ B, IsClopen B → (π : Measure (Pair O G)) B = (μ : Measure (Pair O G)) B) :
    π = μ := by
  have e : π.map pack = μ.map pack := by
    apply ext
    intro B hb
    rw [ProbabilityMeasure.map_apply' _ pack_measurable.aemeasurable (measurable hb),
      ProbabilityMeasure.map_apply' _ pack_measurable.aemeasurable (measurable hb)]
    exact h _ (hb.preimage pack_continuous)
  rw [← unpack_map π, ← unpack_map μ, e]

variable {π : ProbabilityMeasure (Pair O G)} {l : Filter ι}
    {P : ι → ProbabilityMeasure (Pair O G)}

def Converges (P : ι → ProbabilityMeasure (Pair O G)) (l : Filter ι)
    (π : ProbabilityMeasure (Pair O G)) : Prop :=
  ∀ B, IsClopen B → Tendsto (fun i => (P i : Measure (Pair O G)) B) l
    (𝓝 ((π : Measure (Pair O G)) B))

theorem joint_limit (W : Ultrafilter ι) (P : ι → ProbabilityMeasure (Pair O G)) :
    ∃ π, Converges P W π := by
  obtain ⟨μ, hμ⟩ := limit W (fun i => (P i).map pack)
  refine ⟨μ.map unpack, fun B hb => ?_⟩
  rw [ProbabilityMeasure.map_apply' _ unpack_measurable.aemeasurable (measurable_pair hb)]
  have h := hμ _ (hb.preimage unpack_continuous)
  exact h.congr' (Eventually.of_forall fun i =>
    (P i).map_apply' pack_measurable.aemeasurable (measurable (hb.preimage unpack_continuous)))

theorem Converges.marginal [l.NeBot] (h : Converges P l π)
    {ν : ProbabilityMeasure (O → Bool)} (he : ∀ᶠ i in l, Extends ν (P i)) :
    Extends ν π := by
  apply ext
  intro B hb
  rw [ProbabilityMeasure.map_apply' _ measurable_fst.aemeasurable (measurable hb)]
  apply tendsto_nhds_unique (h _ (hb.preimage continuous_fst))
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with i hi
  unfold Extends at hi
  rw [← hi, ProbabilityMeasure.map_apply' _ measurable_fst.aemeasurable (measurable hb)]

theorem Converges.invariant [l.NeBot] (h : Converges P l π)
    {f : Pair O G → Pair O G} (hc : Continuous f) (hm : Measurable f)
    (hi : ∀ᶠ i in l, (P i).map f = P i) : π.map f = π := by
  apply pair_ext
  intro B hb
  rw [ProbabilityMeasure.map_apply' _ hm.aemeasurable (measurable_pair hb)]
  apply tendsto_nhds_unique (h _ (hb.preimage hc))
  apply (h B hb).congr'
  filter_upwards [hi] with i e
  exact (congrArg (fun p : ProbabilityMeasure (Pair O G) => (p : Measure (Pair O G)) B)
    e.symm).trans ((P i).map_apply' hm.aemeasurable (measurable_pair hb))

end Idempotent_Ultrafilters.Law.Cube
