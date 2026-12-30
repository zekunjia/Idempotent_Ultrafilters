module

public import Idempotent_Ultrafilters.LawReindexBounded
public import Idempotent_Ultrafilters.MassObserveSupply

/-! # A uniform comparison family before choosing the enumeration -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set MeasureTheory Words Law.Orbit Collapse RelativeL

set_option synthInstance.maxSize 512

variable {M D : Set V} {K : V} {G : Set (P K)}

/-- The earlier model, the reservoir and the catalog can all be chosen
before the enumeration. The latter need be coded only in the large
universe. No interpretation, comparison or completeness premise is
needed in addition to the hypotheses on the array rule. -/
theorem reindexed_law (e : InaccessibleCut M D K) (h : TransitiveZF M) (hm : M.Countable)
    (hc : InternalChoice M) (hl : build M ∅ = M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    ∀ F : Words.Family, Arrays.Internal (overReals W) F → Coherent F →
      Arrays.Total (overReals W) F →
      ∃ r ∈ reals W, RecordParameter W K F r ∧
        ∀ X ∈ reals W, X.Infinite → ∃ b : Bundle e h G F r,
          b.reservoir ⊆ X ∧ X ∈ b.base ∧
          ∀ C : Listing, ∀ f : ℕ → ℕ, (∀ i, C.term i = b.catalog.term (f i)) →
            Function.Surjective f → omegaGraph (fun i => nat (f i)) ∈ W →
            b.data.Complete (b.listing.pos ∘ f) ∧
            ∃ U : Set Law.Sample, MeasurableSet U ∧
              ((b.listing.law numbers).map (Reindex.pull f)).toMeasure U = 1 ∧
              ∀ z ∈ U, Dyadic.sampleCode (Dyadic.weave numbers) z ∈ reals W →
                BoundedSample W b.small K C.tests z ∧
                ∃! t : Bool, ∀ Y ∈ reals W,
                  Law.Realizes C.tests z Y → SoundOn F (support z.1) t Y := by
  intro W F int co tot
  obtain ⟨r,mr,test⟩ := record_parameter e h hm hc hl hg F int
  refine ⟨r,mr,test,fun X mx xi => ?_⟩
  obtain ⟨b,sub,xb⟩ := build_bundle e h hc hg hm F mr
    (fun _ m a => m.compare_records hm hc hl hg F int co tot r a test) mx xi
  exact ⟨b,sub,xb,fun _ _ t onto mf =>
    ⟨b.complete onto,b.reindex_bounded hm hc hl hg int co tot test t onto mf⟩⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
