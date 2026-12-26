module

public import Idempotent_Ultrafilters.SampleLarge

/-! # Obstruction to charged presentations of generically coupled laws -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

variable {M N D : Set V} {K a b : V} {G : Set (P K)}

open Law MeasureTheory Rel.Profile

/-- The generic family, the test catalog, and the measure may all depend on
the stage. Neither uniformity over catalogs nor a ground code for the entire
measure is needed. -/
theorem charge_obstruction (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {J : Mixed.Family} (hj : EndpointIdeal (realInner ((site h e.height).ext G)) J) :
    let W := (site h e.height).ext G
    ∃ a ∈ K, ∀ b, ∀ hb : b ∈ K, a ⊆ b →
    ∀ (T : Set (Reservoir W)), Generic T →
    ∀ (ν : Measure Law.Sample) [IsProbabilityMeasure ν] (σ : ℕ → Words.Word) (F : Tests),
      Function.Injective σ → (∀ i m, Measurable (fun s => F i s m)) →
      (∀ A ∈ reals W, ∀ X ∈ genericFamily T, Coupled ν (Paired F (σ '' A) X)) →
      ¬ Sample.Presented D ((site h (h.transitive e.height hb)).ext (trace b G)) W ν σ F := by
  intro W
  have mo := models e h hc hg
  have count : W.Countable := ((site h e.height).names_countable hm).image _
  have ideal := hj.enlarge (realInner.subset W) mo.reals_eq
  obtain ⟨a,ha,x,hx,φ,he⟩ := late_definition e h hc hg hj
  refine ⟨a,ha,?_⟩
  intro b hb ab T ht ν _ σ F inj hf couple hp
  obtain ⟨P,wp,cl,sound,large⟩ :=
    presentation_large e h hm hc hg hb ideal (stage_up e h hg ha hb ab hx) φ he hf hp
  exact large.not_ge (generic_half mo.outer count mo.choice ideal ht wp cl sound inj hf couple)

end Idempotent_Ultrafilters.Universe.Collapse
