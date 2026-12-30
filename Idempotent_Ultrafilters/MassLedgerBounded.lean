module

public import Idempotent_Ultrafilters.MassLedgerChart
public import Idempotent_Ultrafilters.MassLedgerRegistryListing
public import Idempotent_Ultrafilters.MassLedgerSize
public import Idempotent_Ultrafilters.LawBoundedReading
public import Idempotent_Ultrafilters.PureStems
public import Idempotent_Ultrafilters.PureBarrier

/-! # Realizers and bounded-parameter witnesses for the registry chart -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Collapse RelativeL

variable {N U : Set V} {T : Law.Tests} {z : Law.Sample}

/-- Every finite agreement pattern belongs to the free family. The
enumeration need not be an element of the model whose reals it lists. -/
theorem realizes_of_free (hU : TransitiveZF U)
    (cov : range (Law.testSet T z) = reals U)
    (ultra : Mixed.FreeOn (reals U) (answerFamily T z))
    (bit : ∀ i, Law.testSet T z i ∈ answerFamily T z ↔ z.2 i = true) :
    ∃ Y, Law.Realizes T z Y := by
  let A (i : ℕ) := {m | T i z m = z.2 i}
  have mem (i : ℕ) : A i ∈ answerFamily T z := by
    by_cases e : z.2 i = true
    · simpa only [A,e,Law.testSet] using (bit i).mpr e
    have b := (ultra.either _ (cov.subset (mem_range_self i))).resolve_left ((bit i).not.mpr e)
    have eq : A i = (Law.testSet T z i)ᶜ := by
      ext m
      exact ⟨fun h no => e (Eq.trans (Eq.symm h) no),
        fun no => Bool.eq_iff_iff.mpr (iff_of_false no e)⟩
    rwa [eq]
  have r : ∃ Y ⊆ univ, Law.Realizes T z Y := by
    apply Law.realizer_iff.mpr
    intro L
    have all := Pure.finite_intersection ultra L.finite_toSet A (fun i _ => mem i)
    exact (Pure.large_infinite hU ultra all).mono fun m hm => ⟨mem_univ _,hm⟩
  obtain ⟨Y,_,ok⟩ := r
  exact ⟨Y,ok⟩

namespace Registry.Chart

variable {h₀ : TransitiveZF N} {hc₀ : InternalChoice N}
    {ν : ProbabilityMeasure (Signals N (carrier h₀))} (c : Chart h₀ hc₀ ν)
    {H : Set c.model.stage.P}

theorem realizes (gen : c.model.stage.site.GroundGeneric H)
    (cov : range (Law.testSet T z) = reals (c.model.stage.site.ext H))
    (ultra : Mixed.FreeOn (reals (c.model.stage.site.ext H)) (answerFamily T z))
    (bit : ∀ i, Law.testSet T z i ∈ answerFamily T z ↔ z.2 i = true) :
    ∃ Y, Law.Realizes T z Y :=
  realizes_of_free (c.model.stage.site.generic_extension h₀ gen) cov ultra bit

variable {M D : Set V} {K : V} {G : Set (P K)}
  {e : InaccessibleCut M D K} {h : TransitiveZF M}

/-- Once the decoded labels are internal, the entire chart extension is
an intermediate model, with no complete list of auxiliary rows required. -/
theorem bounded (hc : InternalChoice M) (hl : build M ∅ = M)
    (hg : (site h e.height).GroundGeneric G) (m : Intermediate e h G N)
    (gen : c.model.stage.site.GroundGeneric H)
    (labels : c.model.stage.site.labels H ∈ (site h e.height).ext G)
    (seed : ∃ Z ∈ reals (c.model.stage.site.ext H), numbers ⁻¹' Z = support z.1)
    (cov : range (Law.testSet T z) = reals (c.model.stage.site.ext H))
    (inside : family (answerFamily T z) ∈ c.model.stage.site.ext H)
    (ultra : Mixed.FreeOn (reals (c.model.stage.site.ext H)) (answerFamily T z))
    (bit : ∀ i, Law.testSet T z i ∈ answerFamily T z ↔ z.2 i = true) :
    System.BoundedSample ((site h e.height).ext G) N K T z := by
  let S := c.model.stage.site
  have size := (c.model.size e h hc hg m (Registry.hered h₀ hc₀)).2
  obtain ⟨B,mb,g,df,onto⟩ := mass_cover e h hc hg m hc₀ S.inside size
  have inter := m.extend_covered hc hg S mb df onto gen labels
  have ac := S.full_choice h₀ gen.1 inter.zf hc₀
  obtain ⟨u,hu,b,bw,sb,eb⟩ := inter.bounded_parameter hc hl hg ac
  obtain ⟨Z,mz,eq⟩ := seed
  obtain ⟨A,ma,ea⟩ := shifted_mask _ inter.zf Z mz
  obtain ⟨i,hi,below⟩ := inter.below
  obtain ⟨Y,my,py⟩ := pseudo_below e h hc hg hi inter.zf below _ inside ultra
  refine ⟨⟨Y,my,realized_of_pseudo cov ultra bit py⟩,u,hu,b,bw,sb,?_⟩
  dsimp only
  rw [← eb]
  exact ⟨S.includes h₀ gen.1,ac,⟨A,ma,ea.trans eq⟩,cov,inside,ultra,
    fun _ => ⟨answerFamily.pseudo,realized_of_pseudo cov ultra bit⟩⟩

end Registry.Chart

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
