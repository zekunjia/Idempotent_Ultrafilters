module

public import Idempotent_Ultrafilters.LawReindexLookup
public import Idempotent_Ultrafilters.LawReindexBounded

/-! # A common conull set for every ground test

The master profile supplies one answer per test program, not a new
choice of answers for each listing. Its projections to compiled
listings have exactly the prescribed marginals. The statements about
test equations hold simultaneously even for external enumerations;
only the claim of internal availability uses a coded enumeration.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.ListAll

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL

set_option synthInstance.maxSize 512

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}
  {d : System N W v R} (l : d.ListAll)

theorem projection (hm : N.Countable) (hv : univ ∈ v) (p : ℕ → Program N) :
    (l.law numbers).map (Reindex.pull (l.number ∘ p)) =
      d.law.map (sample numbers.toEmbedding (fun i => (p i).tag d)) := by
  rw [law,Law.Cube.map_map _ (Reindex.continuous _).measurable (sample_measurable _ _)]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.map_congr
  filter_upwards [d.chart_hits hm,d.profile hm hv] with y hit prof
  refine Prod.ext rfl (funext fun i => Bool.eq_iff_iff.mpr ?_)
  change y (.inr (l.pos (l.number (p i)),none)) = true ↔
    y (.inr ((p i).tag d,none)) = true
  rw [← prof.1.answer,← prof.1.answer,(hit.2 _).2,(hit.2 _).2]
  simp only [filterRow,l.row_number]

/-- For coded listings, the projection is internal in the extension
and admits the same couplings. Injectivity is not required. -/
theorem projects (hm : N.Countable) (hv : univ ∈ v) (hw : TransitiveZF W) (sub : N ⊆ W)
    (E : Encoding) (C : Listing) (small : ∀ i, E.raw numbers.toEmbedding (C.term i) ∈ N)
    (outer : omegaGraph (fun i => E.raw numbers.toEmbedding (C.term i)) ∈ W) :
    let L := E.present numbers.toEmbedding C small outer
    let f := l.number ∘ L.program
    let ν := (l.law numbers).map (Reindex.pull f)
    MapCode W f ∧ ν = L.marginal d ∧
      ∀ A ∈ reals W, ∀ X ∈ reals W, X ⊆ R → X.Infinite →
        ∃ π : ProbabilityMeasure Triple,
          Coupling C ν.toMeasure (numbers ⁻¹' A) π ∧ Meets C (numbers ⁻¹' A) π X := by
  intro L f ν
  have eq : ν = L.marginal d := l.projection hm hv L.program
  refine ⟨l.number_mem hw sub L.available,eq,?_⟩
  rw [eq]
  exact fun _ ma _ mx sx xi => L.coupled d hw sub ma mx sx xi

theorem Renders.equation {l : d.ListAll} {T : Law.Tests} {z : Law.Sample} {Y : Set ℕ}
    (ok : l.Renders T z) (a : Law.Realizes T z Y)
    (E : Encoding) (t : Law.Term) (mt : E.raw numbers.toEmbedding t ∈ N)
    (kids : E.Children numbers.toEmbedding N t) :
    ∃ k, ∀ m ∈ Y, k ≤ m →
      t.test ((z.1,fun n => ((t.child n).map (l.reply E z)).getD false),m) = l.reply E z t := by
  obtain ⟨k,hk⟩ := a.2 (l.number (E.program numbers.toEmbedding t mt))
  refine ⟨k,fun m my km => ?_⟩
  rw [ok E t mt kids m,hk m my km]
  rw [reply,dite_eq_left mt]

theorem universal (hm : N.Countable) (hv : univ ∈ v) :
    ∃ A : Law.Catalog, let T := (Listing.ofCatalog A).tests
      ∃ U : Set Law.Sample, MeasurableSet U ∧ (l.law numbers).toMeasure U = 1 ∧
        ∀ z ∈ U, d.Single l.pos numbers.toEmbedding T univ z ∧ l.Renders T z := by
  obtain ⟨A,a⟩ := l.catalog numbers hv
  let T := (Listing.ofCatalog A).tests
  let : Countable (Member d.B) := countable_member d.model hm d.labels_mem
  let _ : MetricSpace (Sheet d.B) := TopologicalSpace.metrizableSpaceMetric _
  have cont : Continuous (sample numbers.toEmbedding l.pos) :=
    (continuous_pi fun _ => continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)
  have ok := (l.complete.single hm hv a).and (l.renders hm hv a)
  obtain ⟨U,mu,eq,sub⟩ := conull_image cont ok
  refine ⟨A,U,mu,eq,fun z hz => ?_⟩
  obtain ⟨y,hy,rfl⟩ := sub hz
  exact hy

variable {M D : Set V} {K : V} {G : Set (P K)}
  {e : InaccessibleCut M D K} {h : TransitiveZF M}
  {F : Words.Family} {r : Set ℕ}

/-- The ground-code library and the map into the master profile are
both enumerable in the extension. Every term is evaluated on the same
sample, and every realizer of the full profile solves all its ground
equations. -/
theorem ground_reading (hm : M.Countable) (hc : InternalChoice M) (hl : build M ∅ = M)
    (hg : (site h e.height).GroundGeneric G)
    (int : Arrays.Internal (overReals ((site h e.height).ext G)) F) (co : Coherent F)
    (tot : Arrays.Total (overReals ((site h e.height).ext G)) F)
    (test : RecordParameter ((site h e.height).ext G) K F r)
    {s : System N ((site h e.height).ext G) v R} (b : s.ListAll)
    (m : Intermediate e h G N) (mr : r ∈ reals N) (hv : univ ∈ v) :
    let W := (site h e.height).ext G
    ∃ p : ℕ → Program N, omegaGraph (fun i => (p i).raw) ∈ W ∧
      Function.Surjective p ∧ MapCode W (b.number ∘ p) ∧
      ∃ A : Law.Catalog, let T := (Listing.ofCatalog A).tests
        ∃ U : Set Law.Sample, MeasurableSet U ∧ (b.law numbers).toMeasure U = 1 ∧
          ∀ z ∈ U, b.Renders T z ∧
            (Dyadic.sampleCode (Dyadic.weave numbers) z ∈ reals W →
              BoundedSample W N K T z ∧
              ∃! t : Bool, ∀ Y ∈ reals W, Law.Realizes T z Y → SoundOn F (support z.1) t Y) := by
  intro W
  have hw := (site h e.height).generic_extension h hg
  obtain ⟨p,mp,hp⟩ := Program.enumerate e h hc hg m s.choice
  obtain ⟨A,U,mu,eq,ok⟩ := b.universal (m.countable hm) hv
  refine ⟨p,mp,hp,b.number_mem hw (m.sub hg) mp,A,U,mu,eq,
    fun z hz => ⟨(ok z hz).2,fun mz => ?_⟩⟩
  have a := b.bounded hc hl hg m (ok z hz).1 mz
  exact ⟨a,a.sound (e := e) hc hl hg hm mr int co tot test⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.ListAll
