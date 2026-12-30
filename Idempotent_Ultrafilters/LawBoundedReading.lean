module

public import Idempotent_Ultrafilters.LawBoundedIntermediate
public import Idempotent_Ultrafilters.LawBorelBundle
public import Idempotent_Ultrafilters.ComparisonExact

/-!
# Reading one sample in a bounded-parameter model

The forcing used to read a sample is a forcing over the earlier model,
not necessarily over the constructible ground. Code the resulting choice
model only after identifying it as an intermediate model in the collapse.
The comparison bit then uses the same parameter as before the sample.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set Words Collapse RelativeL

set_option synthInstance.maxSize 512

variable {M D N : Set V} {v : Mixed.Family} {R X : Set ℕ}
  {K : V} {G : Set (P K)} {e : InaccessibleCut M D K} {h : TransitiveZF M}
  {T : Law.Tests} {z : Law.Sample} {F : Words.Family} {r : Set ℕ}

/-- The test rows cover precisely the reals of the bounded-parameter
model. All realizers, even external ones, determine the same filter. -/
def BoundedSample (W N : Set V) (K : V) (T : Law.Tests) (z : Law.Sample) : Prop :=
  (∃ Y ∈ reals W, Law.Realizes T z Y) ∧
  ∃ a ∈ K, ∃ b ∈ W, b ⊆ a ∧
    let U := overSubset W a b
    N ⊆ U ∧ InternalChoice U ∧
    (∃ A ∈ reals U, Arrays.mask A = support z.1) ∧
    range (Law.testSet T z) = reals U ∧ family (answerFamily T z) ∈ U ∧
    Mixed.FreeOn (reals U) (answerFamily T z) ∧
    ∀ Y, Law.Realizes T z Y ↔ Pseudo (answerFamily T z) Y

variable (hc : InternalChoice M) (hl : build M ∅ = M) (hg : (site h e.height).GroundGeneric G)
include hc hl hg

theorem Single.bounded {d : System N ((site h e.height).ext G) v R} {s : ℕ → Member d.B}
    (m : Intermediate e h G N) (a : d.Single s numbers.toEmbedding T X z) (f : d.Complete s)
    (ms : omegaGraph (fun i => (s i).val) ∈ (site h e.height).ext G)
    (mp : {i | T i z 0 = true} ∈ reals ((site h e.height).ext G)) :
    BoundedSample ((site h e.height).ext G) N K T z := by
  obtain ⟨_,J,jg,j0,⟨Z,mz,eq⟩,cov,inside,ultra,bit,_,every⟩ := a
  have hw := (site h e.height).generic_extension h hg
  have labels := f.recover hw (m.sub hg) ms jg mp (fun i => j0 i 0)
  have size := (mass_size e h hc hg m d.choice d.universe_mem d.hered d.sub d.stage rfl).2
  obtain ⟨B,mb,g,df,onto⟩ := mass_cover e h hc hg m d.choice d.stage.site.inside size
  have inter := m.extend_covered hc hg d.stage.site mb df onto jg labels
  have ac := d.stage.site.full_choice d.model jg.1 inter.zf d.choice
  obtain ⟨u,hu,b,bw,sb,eb⟩ := inter.bounded_parameter hc hl hg ac
  obtain ⟨A,ma,ea⟩ := shifted_mask _ inter.zf Z mz
  obtain ⟨i,hi,below⟩ := inter.below
  obtain ⟨Y,my,py⟩ := pseudo_below e h hc hg hi inter.zf below _ inside ultra
  refine ⟨⟨Y,my,realized_of_pseudo cov ultra bit py⟩,u,hu,b,bw,sb,?_⟩
  dsimp only
  rw [← eb]
  exact ⟨d.stage.site.includes d.model jg.1,ac,⟨A,ma,ea.trans eq⟩,cov,inside,ultra,
    fun Y => ⟨every Y,realized_of_pseudo cov ultra bit⟩⟩

theorem ListAll.bounded {d : System N ((site h e.height).ext G) v R}
    (l : d.ListAll) (m : Intermediate e h G N)
    (cert : d.Single l.pos numbers.toEmbedding T X z)
    (mz : Dyadic.sampleCode (Dyadic.weave numbers) z ∈ reals ((site h e.height).ext G)) :
    BoundedSample ((site h e.height).ext G) N K T z := by
  have hw := (site h e.height).generic_extension h hg
  exact cert.bounded hc hl hg m l.complete (l.available_pos hw (m.sub hg))
    (l.column hw (m.sub hg) cert mz 0)

/-- The bit is unique because the realized sets coincide with all
pseudo-intersections of the recovered ultrafilter. -/
theorem BoundedSample.sound (hm : M.Countable) (mr : r ∈ reals N)
    (int : Arrays.Internal (overReals ((site h e.height).ext G)) F) (co : Coherent F)
    (tot : Arrays.Total (overReals ((site h e.height).ext G)) F)
    (test : RecordParameter ((site h e.height).ext G) K F r)
    (read : BoundedSample ((site h e.height).ext G) N K T z) :
    ∃! t : Bool, ∀ Y ∈ reals ((site h e.height).ext G),
      Law.Realizes T z Y → SoundOn F (support z.1) t Y := by
  obtain ⟨_,a,ha,b,mb,sb,sub,_,⟨A,ma,ea⟩,_,mw,fw,every⟩ := read
  have bit := array_comparison_any e h hm hc hl hg ha mb sb F int co tot r
    (sub (mem_reals.mp mr)) test A ma _ mw fw
  simpa only [ea,← every] using bit

namespace Bundle

variable (b : Bundle e h G F r)

theorem bounded_reading (hz : z ∈ b.region)
    (mz : Dyadic.sampleCode (Dyadic.weave numbers) z ∈ reals ((site h e.height).ext G)) :
    let W := (site h e.height).ext G
    let T := (Law.Orbit.Listing.ofCatalog b.catalog).tests
    BoundedSample W b.small K T z ∧
      ∃ t : Bool, ∀ Y ∈ reals W, Law.Realizes T z Y → SoundOn F (support z.1) t Y :=
  ⟨b.listing.bounded hc hl hg b.mid (b.certified z hz) mz,(b.reads z hz mz).2.2⟩

/-- A single real in the full extension codes the conull region. Both
the earlier and later choice models have bounded parameters. -/
theorem borel_bounded (hm : M.Countable) :
    let W := (site h e.height).ext G
    let T := Rel.Profile.Tag.reading b.listing.address
    (∃ a ∈ K, ∃ c ∈ W, c ⊆ a ∧ b.small = overSubset W a c) ∧
    ∃ u ∈ reals W, IsGδ (Sample.region u) ∧
      (b.listing.law numbers).toMeasure (Sample.region u) = 1 ∧
      ∀ z ∈ Sample.region u, Rel.Profile.Tag.raw z ∈ reals W → BoundedSample W b.small K T z := by
  intro W T
  obtain ⟨u,mu,p,eq,single⟩ := b.borel_single hm hc hg
  exact ⟨b.mid.bounded_parameter hc hl hg b.data.choice,u,mu,p,eq,
    fun z hz mz => b.listing.bounded hc hl hg b.mid (single z hz) mz⟩

theorem borel_bounded_reading (hm : M.Countable)
    (int : Arrays.Internal (overReals ((site h e.height).ext G)) F) (co : Coherent F)
    (tot : Arrays.Total (overReals ((site h e.height).ext G)) F)
    (test : RecordParameter ((site h e.height).ext G) K F r) :
    let W := (site h e.height).ext G
    let T := Rel.Profile.Tag.reading b.listing.address
    ∃ u ∈ reals W, IsGδ (Sample.region u) ∧
      (b.listing.law numbers).toMeasure (Sample.region u) = 1 ∧
      ∀ z ∈ Sample.region u, Rel.Profile.Tag.raw z ∈ reals W →
        BoundedSample W b.small K T z ∧
        ∃! t : Bool, ∀ Y ∈ reals W, Law.Realizes T z Y → SoundOn F (support z.1) t Y := by
  intro W T
  obtain ⟨_,u,mu,g,p,all⟩ := b.borel_bounded hc hl hg hm
  refine ⟨u,mu,g,p,fun z hz mz => ?_⟩
  have read := all z hz mz
  exact ⟨read,read.sound (e := e) hc hl hg hm b.parameter int co tot test⟩

end Bundle

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
