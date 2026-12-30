module

public import Idempotent_Ultrafilters.LawReindexSound
public import Idempotent_Ultrafilters.LawReindexTransfer
public import Idempotent_Ultrafilters.LawBoundedReading

/-! # Single-sample comparison for enumerations of a full ground family

The sound bit is unique. The earlier choice model is preserved by the
coded change of enumeration; the later one is obtained from a bounded
ordinal parameter, and all its reals are test rows.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Words Law.Orbit Collapse RelativeL

set_option synthInstance.maxSize 512

variable {M D N W : Set V} {K : V} {G : Set (P K)}
  {e : InaccessibleCut M D K} {h : TransitiveZF M}
  {F : Words.Family} {r R : Set ℕ} {v : Mixed.Family} {C : Listing} {f : ℕ → ℕ}

def System.ListAll.renumber {d : System N W v R} (l : d.ListAll)
    (hw : TransitiveZF W) (onto : Function.Surjective f)
    (mf : omegaGraph (fun i => nat (f i)) ∈ W) : d.ListAll where
  entry := l.entry ∘ f
  onto := l.onto.comp onto
  available := omegaGraph_of_term hw (Diagonal.term hw l.available
    (apply_number hw mf ((Universe.first W 0).num hw)))

variable (hm : M.Countable) (hc : InternalChoice M) (hl : build M ∅ = M)
  (hg : (site h e.height).GroundGeneric G)
  (int : Arrays.Internal (overReals ((site h e.height).ext G)) F) (co : Coherent F)
  (tot : Arrays.Total (overReals ((site h e.height).ext G)) F)
  (test : RecordParameter ((site h e.height).ext G) K F r)

include hm hc hl hg int co tot test

namespace System

theorem Bundle.reindex_bounded (b : Bundle e h G F r)
    (terms : ∀ i, C.term i = b.catalog.term (f i))
    (onto : Function.Surjective f)
    (mf : omegaGraph (fun i => nat (f i)) ∈ (site h e.height).ext G) :
    let W := (site h e.height).ext G
    let ν := (b.listing.law numbers).map (Reindex.pull f)
    ∃ U : Set Law.Sample, MeasurableSet U ∧ ν.toMeasure U = 1 ∧
      ∀ z ∈ U, Dyadic.sampleCode (Dyadic.weave numbers) z ∈ reals W →
        BoundedSample W b.small K C.tests z ∧
        ∃! t : Bool, ∀ Y ∈ reals W, Law.Realizes C.tests z Y → SoundOn F (support z.1) t Y := by
  intro W ν
  obtain ⟨U,mu,eq,ok⟩ := b.reindex hg terms onto mf
  refine ⟨U,mu,eq,fun z hz mz => ?_⟩
  let l := b.listing.renumber ((site h e.height).generic_extension h hg) onto mf
  have p := l.bounded hc hl hg b.mid (ok z hz).1 mz
  exact ⟨p,p.sound (e := e) hc hl hg hm b.parameter int co tot test⟩

/-- Any independently compiled presentation containing the displayed
family works. The comparison uses only the original record parameter;
there is no completeness hypothesis about the compiler's output. -/
theorem ListAll.presentation_reading
    {d : System N ((site h e.height).ext G) v R}
    (l : d.ListAll) (m : Intermediate e h G N) (mr : r ∈ reals N) (hv : univ ∈ v) :
    let W := (site h e.height).ext G
    ∃ A : Law.Catalog,
      Interprets d.law numbers.toEmbedding l.pos (Listing.ofCatalog A).tests ∧
      ∀ C : Listing, range A.term ⊆ range C.term →
        ∀ L : Circuit.Presentation N W numbers.toEmbedding C,
          d.Complete (L.labels d) ∧
          ∃ U : Set Law.Sample, MeasurableSet U ∧ (L.marginal d).toMeasure U = 1 ∧
            ∀ z ∈ U, Dyadic.sampleCode (Dyadic.weave numbers) z ∈ reals W →
              BoundedSample W N K C.tests z ∧
              ∃! t : Bool, ∀ Y ∈ reals W,
                Law.Realizes C.tests z Y → SoundOn F (support z.1) t Y := by
  intro W
  obtain ⟨A,ia,ok⟩ := l.complete_family (m.countable hm) hv numbers
  refine ⟨A,ia,fun C sub L => ?_⟩
  have full := ok C sub _ (L.interprets d)
  obtain ⟨U,mu,eq,cert⟩ := L.single (m.countable hm) hv full
  refine ⟨full,U,mu,eq,fun z hz mz => ?_⟩
  have hw := (site h e.height).generic_extension h hg
  obtain ⟨a,b⟩ := Dyadic.sample_parts hw mz
  have seed : numbers.toEmbedding ⁻¹' {i | z.1 (numbers.symm i) = true} = support z.1 := by
    ext t
    change z.1 (numbers.symm (numbers t)) = true ↔ z.1 t = true
    rw [Equiv.symm_apply_apply]
  have col := L.column_mem d hw (m.sub hg) a seed b (L.respects_of_single d (cert z hz)) 0
  have p := (cert z hz).bounded hc hl hg m full (L.labels_mem d hw (m.sub hg)) col
  exact ⟨p,p.sound (e := e) hc hl hg hm mr int co tot test⟩

end System

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
