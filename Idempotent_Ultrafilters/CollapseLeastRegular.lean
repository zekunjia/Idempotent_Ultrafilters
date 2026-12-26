module

public import Idempotent_Ultrafilters.CollapseUniform
public import Idempotent_Ultrafilters.RelativeLReals

/-! # Complete Ramseyness and local uniformization in the least real model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName RelativeL

variable {M D : Set V} {K : V} {G : Set (P K)}

theorem over_reals_uniform (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    UniformDomain (overReals ((site h e.height).ext G)) := by
  have mo := models e h hc hg
  have n := least_reals mo.outer
  exact uniform_of_sub e h hm hc hg n.toRealModel
    (n.dependent mo.outer (mo.choice.dependentChoice mo.outer))
    (n.least _ (RealModel.inner mo.outer))

/-- Extract a selector whose internal graph has exactly the infinite subsets
of the chosen reservoir as its domain. Values of β elsewhere are immaterial. -/
theorem over_reals_selection (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let N := overReals ((site h e.height).ext G)
    ∀ A ∈ reals N, A.Infinite → ∀ R ∈ N,
      (∀ E ∈ reals N, E ⊆ A → E.Infinite → ∃ Z ∈ reals N, ZFSet.pair (real E) (real Z) ∈ R) →
      ∃ Y ∈ reals N, Y ⊆ A ∧ Y.Infinite ∧ ∃ β : Set ℕ → Set ℕ,
        (∀ E ∈ reals N, E ⊆ Y → E.Infinite →
          β E ∈ reals N ∧ ZFSet.pair (real E) (real (β E)) ∈ R) ∧
        ∃ g ∈ N, ∀ z, z ∈ g ↔ ∃ E ∈ reals N, E ⊆ Y ∧ E.Infinite ∧
          ZFSet.pair (real E) (real (β E)) = z := by
  intro N A ha ai R hr tot
  have hn : TransitiveZF N := (least_reals (models e h hc hg).outer).zf
  obtain ⟨Y,hy,ys,yi,q,hq,fq,sel⟩ := over_reals_uniform e h hm hc hg A ha ai R hr tot
  let β := fun E : Set ℕ => asReal (applyGraph q (real E))
  refine ⟨Y,hy,ys,yi,β,?_,?_⟩
  · intro E he sub inf
    obtain ⟨Z,hz,hit,ok⟩ := sel E he sub inf
    have eq : β E = Z := by simp only [β,fq.apply_eq hit,asReal_real]
    rw [eq]
    exact ⟨hz,ok⟩
  obtain ⟨W,hw,ew⟩ := hn.power _ hy
  obtain ⟨T,ht,et⟩ := (infinite_def hn ((first N 0).toReal hn)).separate hn hw
  have d := ((Term.param hq).app (first N 0) hn (fun _ _ => fq)).toReal hn
  obtain ⟨g,mg,eg⟩ := d.graph_mem hn ht
  refine ⟨g,mg,fun z => (eg z).trans ?_⟩
  constructor
  · rintro ⟨a,ma,rfl⟩
    obtain ⟨aW,inf⟩ := (et a).mp ma
    obtain ⟨mem,sub⟩ := (ew a).mp aW
    obtain ⟨E,rfl⟩ := subset_omega_iff.mp
      (show a ⊆ ZFSet.omega from fun _ hmem => real_subset_omega Y (sub hmem))
    rw [asReal_real] at inf
    exact ⟨E,mem,fun _ hi => mem_real.mp (sub (mem_real.mpr hi)),inf,rfl⟩
  · rintro ⟨E,he,sub,inf,rfl⟩
    refine ⟨real E,(et _).mpr ⟨(ew _).mpr ⟨he,?_⟩,by rwa [asReal_real]⟩,rfl⟩
    intro a ma
    obtain ⟨i,hi,rfl⟩ := mem_real_iff.mp ma
    exact mem_real.mpr (sub hi)

theorem over_reals_completely_ramsey (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let N := overReals ((site h e.height).ext G)
    ∀ X : Mixed.Family, family X ∈ N → ∀ s : Set ℕ, s.Finite →
      ∀ A ∈ reals N, A.Infinite → (∀ i ∈ s, ∀ j ∈ A, i < j) →
        ∃ B ∈ reals N, B ⊆ A ∧ B.Infinite ∧ ∀ E ∈ reals N, E ⊆ B → E.Infinite →
          (s ∪ E ∈ X ↔ s ∪ B ∈ X) := by
  intro N X hX
  have mo := models e h hc hg
  have n := least_reals mo.outer
  have inc := n.least _ (RealModel.inner mo.outer)
  rw [show reals N = _ from n.same.trans mo.reals_eq.symm]
  exact completely_ramsey e h hm hc hg X (inc hX)

end Idempotent_Ultrafilters.Universe.Collapse
