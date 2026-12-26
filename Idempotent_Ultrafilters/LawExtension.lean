module

public import Idempotent_Ultrafilters.LawLimit

/-!
# Simultaneously satisfying mixed constraints and symmetries

For every finite list of forbidden rectangles and transformations, suppose
a joint law exists with the prescribed old marginal. A weak cluster law
then works for all constraints. Neither the transformations nor the family
of forbidden rectangles needs to be countable.
-/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace Idempotent_Ultrafilters.Law

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [MetrizableSpace X]
    [MetrizableSpace Y] [BorelSpace X] [BorelSpace Y]
    [CompactSpace X] [CompactSpace Y]

omit [CompactSpace X] in
theorem invariant_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {P : ι → Joint X Y} {π : Joint X Y} (hl : Tendsto P l (𝓝 π))
    {f : X × Y → X × Y} (hc : Continuous f)
    (he : ∀ᶠ i in l, (P i).map f = P i) : π.map f = π := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P π hl hc
  exact tendsto_nhds_unique (h.congr' he) hl

/-- A limit point taken along a filter containing every tail. -/
theorem limit_law {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (P : ι → Joint X Y) :
    ∃ (l : Filter ι) (π : Joint X Y), l.NeBot ∧ l ≤ atTop ∧ Tendsto P l (𝓝 π) := by
  let W := Ultrafilter.of (atTop : Filter ι)
  obtain ⟨π, _, hπ⟩ := isCompact_univ.ultrafilter_le_nhds' (W.map P) univ_mem
  exact ⟨W, π, inferInstance, Ultrafilter.of_le _, hπ⟩

variable {κ γ : Type*} {ν : ProbabilityMeasure X}

/-- The first coordinates of the forbidden rectangles are arbitrary
Borel sets. Only the second coordinates must be open. -/
theorem simultaneous
    {B : κ → Set X} {K : κ → Set Y} {S : γ → X × Y → X × Y}
    (hb : ∀ i, MeasurableSet (B i)) (hk : ∀ i, IsOpen (K i)) (hs : ∀ g, Continuous (S g))
    (h : ∀ (J : Finset κ) (A : Finset γ), ∃ π : Joint X Y, Extends ν π ∧
      (∀ i ∈ J, (π : Measure (X × Y)) (B i ×ˢ K i) = 0) ∧
      (∀ g ∈ A, π.map (S g) = π)) :
    ∃ π : Joint X Y, Extends ν π ∧
      (∀ i, (π : Measure (X × Y)) (B i ×ˢ K i) = 0) ∧ (∀ g, π.map (S g) = π) := by
  classical
  choose P he hn hi using fun z : Finset κ × Finset γ => h z.1 z.2
  obtain ⟨l,π,hl,hle,hπ⟩ := limit_law P
  have he' := Eventually.of_forall (f := l) he
  refine ⟨π, extends_limit hπ he', fun i => ?_, fun g => ?_⟩
  · apply null_limit hπ he' (hb i) (hk i)
    filter_upwards [(eventually_ge_atTop (({i} : Finset κ),(∅ : Finset γ))).filter_mono hle]
      with z hz
    exact hn z i (hz.1 (Finset.mem_singleton_self i))
  · apply invariant_limit hπ (hs g)
    filter_upwards [(eventually_ge_atTop ((∅ : Finset κ),({g} : Finset γ))).filter_mono hle]
      with z hz
    exact hi z g (hz.2 (Finset.mem_singleton_self g))

end Idempotent_Ultrafilters.Law
