module

public import Idempotent_Ultrafilters.CollapseProfiles
public import Idempotent_Ultrafilters.RelCoreCylinders

/-! # Uniform finite-prefix obstruction for intermediate readings -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

variable {M N D : Set V} {K a b : V} {G : Set (P K)}

open Rel.Profile Law MeasureTheory

/-- A single fair invariant law works for every pair of coded trees.
For each positive margin, some finite level of the live prefixes has
mass below one half plus that margin. -/
theorem tree_bound (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    ∃ T : Set (Reservoir W), Generic T ∧ ∃ μ : ProbabilityMeasure TablePoint,
      Cube.marginal μ Sum.inl = fair ∧ (∀ a, μ.map (tableAction a) = μ) ∧
      (∀ (C : Catalog) A X, X ∈ genericFamily T →
        Coupled (μ.val.map C.observe) (Paired C.tests A X)) ∧
      ∀ J, EndpointIdeal (realInner W) J →
        ∃ a, ∃ ha : a ∈ K, ∀ (L : Bool → V) (C : Catalog) (σ : ℕ → Words.Word),
          (∀ b, L b ∈ W) → (∀ b, ∀ A ∈ reals W, ∀ R ∈ reals W,
            Branch (L b) A R → ReadIn e h G ha J C.tests b A R) →
          Function.Injective σ → ∀ ε : ℝ, 0 < ε → ∃ n,
            (μ.val.map C.observe).real (treeEvent L σ C.tests n) < 1 / 2 + ε := by
  intro W
  obtain ⟨T,ht,μ,fairμ,inv,couple,bound⟩ := intermediate_profile_bound e h hm hc hg
  refine ⟨T,ht,μ,fairμ,inv,couple,?_⟩
  intro J hj
  obtain ⟨a,ha,u⟩ := bound J hj
  refine ⟨a,ha,?_⟩
  intro L C σ wl read inj ε pos
  have mo := models e h hc hg
  obtain ⟨R,wr,cl,el,_,mass⟩ := core_masses mo.outer mo.choice wl
  have small := u R C σ wr cl
    (fun b A ma Y my e => read b A ma Y my ((el b A ma Y my).mp e)) inj
  have : IsProbabilityMeasure (μ.val.map C.observe) := (μ.map C.observe).property
  by_contra! big
  exact (not_lt_of_ge small) ((mass σ _ C.tests C.measurable_tests).mpr ⟨ε,pos,big⟩)

end Idempotent_Ultrafilters.Universe.Collapse
