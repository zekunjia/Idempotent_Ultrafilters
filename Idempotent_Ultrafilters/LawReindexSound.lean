module

public import Idempotent_Ultrafilters.LawReindex

/-! # The full-measure reading under any coded enumeration

The conull set is transported along the profile map. Recovering the
original code uses the image of the true answers, not an externally
chosen section of the enumeration.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Words Law.Orbit Collapse
open Law (Sample)

set_option synthInstance.maxSize 512

variable {M D N W : Set V} {K : V} {G : Set (P K)}
  {e : InaccessibleCut M D K} {h : TransitiveZF M}
  {F : Words.Family} {r : Set ℕ} {C L : Listing} {f : ℕ → ℕ} {z : Sample}

namespace Reindex

theorem code (hw : TransitiveZF W) (onto : Function.Surjective f)
    (mf : omegaGraph (fun i => nat (f i)) ∈ W)
    (mz : Dyadic.sampleCode (Dyadic.weave numbers) (pull f z) ∈ reals W) :
    Dyadic.sampleCode (Dyadic.weave numbers) z ∈ reals W := by
  obtain ⟨a,b⟩ := Dyadic.sample_parts hw mz
  rw [Dyadic.sampleCode_weave]
  refine SeedCode.zip_mem hw a ?_
  have p : Definable W fun v : Env 1 =>
      ∃ i, (pull f z).2 i = true ∧ f i = num (v 0) := by
    apply exNat hw
    have i := (Universe.first W 1).num hw
    exact ((i.mem (Term.param (mem_reals.mp b))).congr (fun _ _ => mem_real)).and
      (eqNat (apply_number hw mf i) ((Universe.first W 0).num hw).lift)
  have q : Definable W fun v : Env 1 => z.2 (num (v 0)) = true := by
    apply p.congr
    intro v _
    constructor
    · rintro ⟨i,a,e⟩
      rw [← e]
      exact a
    intro hz
    obtain ⟨i,eq⟩ := onto (num (v 0))
    exact ⟨i,show z.2 (f i) = true by rw [eq,hz],eq⟩
  exact (realAbstraction hw (fun _ : Env 0 => fun i => z.2 i = true) q).closed
    Fin.elim0 (fun i => Fin.elim0 i)

theorem reading (terms : ∀ i, C.term i = L.term (f i)) (onto : Function.Surjective f)
    (hz : Consistent L z.2) (a : System.Reading e h G N F L.tests z) :
    System.Reading e h G N F C.tests (pull f z) := by
  obtain ⟨⟨Y,my,hy⟩,⟨U,mid,inc,seed,inside,free,all⟩,b,bit⟩ := a
  have eq := family_eq terms onto hz
  refine ⟨⟨Y,my,(realizes terms onto hz Y).mpr hy⟩,
    ⟨U,mid,inc,seed,?_,?_,fun Y a => ?_⟩,
    b,fun T mt t => bit T mt ((realizes terms onto hz T).mp t)⟩
  · rwa [eq]
  · rwa [eq]
  · rw [eq]
    exact all _ ((realizes terms onto hz Y).mp a)

end Reindex

namespace System.Bundle

open Reindex

variable (b : Bundle e h G F r)

theorem complete (onto : Function.Surjective f) :
    b.data.Complete (b.listing.pos ∘ f) :=
  (complete_reindex onto).mpr b.listing.complete

/-- Every coded enumeration of the full catalog has the same
single-sample conclusions with its own tests and marginal. The original
small extension and affirmative ultrafilter work simultaneously for
all realizers; no new selection of either witness is needed. -/
theorem reindex (hg : (site h e.height).GroundGeneric G)
    (terms : ∀ i, C.term i = b.catalog.term (f i))
    (onto : Function.Surjective f)
    (mf : omegaGraph (fun i => nat (f i)) ∈ (site h e.height).ext G) :
    let W := (site h e.height).ext G
    let ν := (b.listing.law numbers).map (pull f)
    ∃ U : Set Sample, MeasurableSet U ∧ ν.toMeasure U = 1 ∧
      ∀ z ∈ U, b.data.Single (b.listing.pos ∘ f) numbers.toEmbedding C.tests univ z ∧
        (Dyadic.sampleCode (Dyadic.weave numbers) z ∈ reals W →
          Reading e h G b.small F C.tests z) := by
  intro W ν
  have large : ∀ᵐ y ∂(b.listing.law numbers).toMeasure, y ∈ b.region :=
    (mem_ae_iff_prob_eq_one b.measurable).mpr b.large
  let _ : MetricSpace Sample := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨U,mu,eu,sub⟩ := conull_image (Reindex.continuous f) large
  refine ⟨U,mu,eu,fun z hz => ?_⟩
  obtain ⟨y,hy,rfl⟩ := sub hz
  have t : ∀ i, C.term i = (Listing.ofCatalog b.catalog).term (f i) := terms
  have cons : Consistent (Listing.ofCatalog b.catalog) y.2 :=
    fun _ _ eq => congrArg y.2 (b.catalog.inj eq)
  exact ⟨Reindex.single t onto cons (b.certified y hy),fun mz =>
    Reindex.reading t onto cons (b.reads y hy
      (Reindex.code ((site h e.height).generic_extension h hg) onto mf mz))⟩

end System.Bundle

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
