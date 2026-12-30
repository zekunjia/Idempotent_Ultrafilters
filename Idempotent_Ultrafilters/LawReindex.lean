module

public import Idempotent_Ultrafilters.MassCircuitListing
public import Idempotent_Ultrafilters.MassObserveBundle

/-! # Renumbering a family of ground tests

A new enumeration can have repetitions, and its child lookups may point
to different occurrences of a repeated term.  A map of term indices is
enough: the child lookups need not commute as maps of indices.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Words Law.Orbit
open Law (Sample)

set_option synthInstance.maxSize 512

variable {N W : Set V} {v : Mixed.Family} {R X : Set ℕ}
  {d : System N W v R} {s t : ℕ → Member d.B} {c : Word ↪ ℕ}

theorem System.Complete.mono (a : d.Complete s) (sub : range s ⊆ range t) :
    d.Complete t := by
  intro u
  obtain ⟨i,e⟩ := a u
  obtain ⟨j,b⟩ := sub (mem_range_self i)
  exact ⟨j,by rw [b]; exact e⟩

theorem System.complete_reindex {f : ℕ → ℕ} (hf : Function.Surjective f) :
    d.Complete (s ∘ f) ↔ d.Complete s := by
  have eq : range (s ∘ f) = range s := by rw [range_comp,hf.range_eq,image_univ]
  exact ⟨fun a => a.mono eq.subset,fun a => a.mono eq.symm.subset⟩

namespace Reindex

variable {C L : Listing} {f : ℕ → ℕ} {z : Sample}

def pull (f : ℕ → ℕ) (z : Sample) : Sample := (z.1,z.2 ∘ f)

theorem continuous (f : ℕ → ℕ) : Continuous (pull f) :=
  continuous_fst.prodMk (continuous_pi fun i => (continuous_apply (f i)).comp continuous_snd)

/-- The equality of terms is syntactic, not an assumption on test
outcomes under the given law. -/
theorem tests (terms : ∀ i, C.term i = L.term (f i)) (hz : Consistent L z.2)
    (i m : ℕ) : C.tests i (pull f z) m = L.tests (f i) z m := by
  have eq : C.answers i (pull f z) = L.answers (f i) z := by
    rw [← Circuit.read_children L z hz]
    funext k
    rw [← terms,Circuit.child]
    unfold Listing.answers
    cases C.index i k with
    | none => rfl
    | some j =>
      simp only [Option.map_some,Option.getD_some,terms,Circuit.profile_at L z hz]
      rfl
  rw [Listing.tests,Listing.tests,terms,eq]
  rfl

theorem realizes (terms : ∀ i, C.term i = L.term (f i)) (onto : Function.Surjective f)
    (hz : Consistent L z.2) (Y : Set ℕ) :
    Law.Realizes C.tests (pull f z) Y ↔ Law.Realizes L.tests z Y := by
  simp only [Law.Realizes,tests terms hz]
  exact and_congr_right fun _ => ⟨fun a i => by
    obtain ⟨j,rfl⟩ := onto i
    exact a j,fun a i => a (f i)⟩

theorem rows (terms : ∀ i, C.term i = L.term (f i)) (hz : Consistent L z.2) :
    Law.testSet C.tests (pull f z) = Law.testSet L.tests z ∘ f := by
  funext i
  exact Set.ext fun m => iff_of_eq (congrArg (· = true) (tests terms hz i m))

theorem family_eq (terms : ∀ i, C.term i = L.term (f i)) (onto : Function.Surjective f)
    (hz : Consistent L z.2) :
    answerFamily C.tests (pull f z) = answerFamily L.tests z := by
  unfold answerFamily
  rw [rows terms hz]
  ext A
  constructor
  · exact fun ⟨i,eq,h⟩ => ⟨f i,eq,h⟩
  rintro ⟨i,eq,h⟩
  obtain ⟨j,rfl⟩ := onto i
  exact ⟨j,eq,h⟩

theorem single (terms : ∀ i, C.term i = L.term (f i)) (onto : Function.Surjective f)
    (hz : Consistent L z.2) (a : d.Single s c L.tests X z) :
    d.Single (s ∘ f) c C.tests X (pull f z) := by
  obtain ⟨⟨Y,sub,hy⟩,G,g,hit,seed,cov,inside,free,bit,same,all⟩ := a
  have u := (realizes terms onto hz Y).mpr hy
  refine ⟨⟨Y,sub,u⟩,G,g,fun i m => ?_,seed,?_,?_,?_,answerFamily.answer u,
    fun i j => same (f i) (f j),fun _ r => answerFamily.pseudo r⟩
  · rw [tests terms hz]
    exact hit (f i) m
  · rw [rows terms hz,range_comp,onto.range_eq,image_univ,cov]
  · rwa [family_eq terms onto hz]
  · rwa [family_eq terms onto hz]

theorem interprets (terms : ∀ i, C.term i = L.term (f i))
    (rep : ∀ i j, L.term i = L.term j → s i = s j)
    (a : Interprets d.law c s L.tests) :
    Interprets d.law c (s ∘ f) C.tests := by
  filter_upwards [a] with y hy
  have hz : Consistent L (sample c s y).2 := fun i j e =>
    congrArg (fun t => y (.inr (t,none))) (rep i j e)
  exact fun i m => (tests terms hz i m).trans (hy (f i) m)

end Reindex

namespace Circuit.Encoding

variable (E : Encoding) (c : Word ↪ ℕ) {C L : Listing}
  (u : ∀ i, E.raw c (C.term i) ∈ N) (v' : ∀ i, E.raw c (L.term i) ∈ N)
  (a : omegaGraph (fun i => E.raw c (C.term i)) ∈ W)
  (b : omegaGraph (fun i => E.raw c (L.term i)) ∈ W)

/-- Expanding a compiled enumeration preserves completeness; a
reordering with the same range preserves it in both directions. -/
theorem complete_mono (sub : range C.term ⊆ range L.term)
    (p : d.Complete ((E.present c C u a).labels d)) :
    d.Complete ((E.present c L v' b).labels d) := by
  apply p.mono
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := sub (mem_range_self i)
  exact ⟨j,(E.program c _ (v' j)).tag_eq d _ (E.subtree c _ (by rw [hj]))⟩

theorem complete_iff (eq : range C.term = range L.term) :
    d.Complete ((E.present c C u a).labels d) ↔
      d.Complete ((E.present c L v' b).labels d) :=
  ⟨E.complete_mono c u v' a b eq.subset,E.complete_mono c v' u b a eq.symm.subset⟩

end Circuit.Encoding

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
