module

public import Idempotent_Ultrafilters.LawReindex
public import Idempotent_Ultrafilters.LawProgramMain

/-! # Projection of recurrent symmetric couplings to arbitrary sublistings

The index map need not be injective, surjective, or coded. In particular
the projection works for finite ranges listed with repetitions. Child
lookups need agree only as terms and not as numerical addresses.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Words Law.Orbit Filter
open Law (Sample JointFinite)

variable {C L : Listing} {f : ℕ → ℕ} {ν : ProbabilityMeasure Sample}
    {π : ProbabilityMeasure Triple} {A : Mask} {X : Set ℕ}


namespace Reindex

def triple (f : ℕ → ℕ) (z : Triple) : Triple := (z.1,z.2.1 ∘ f,z.2.2 ∘ f)

theorem triple_continuous (f : ℕ → ℕ) : Continuous (triple f) :=
  continuous_fst.prodMk
    ((continuous_pi fun i => (continuous_apply (f i)).comp continuous_snd.fst).prodMk
      (continuous_pi fun i => (continuous_apply (f i)).comp continuous_snd.snd))

theorem consistent (terms : ∀ i, C.term i = L.term (f i)) {b : ℕ → Bool}
    (a : Consistent L b) : Consistent C (b ∘ f) :=
  fun i j e => a (f i) (f j) ((terms i).symm.trans (e.trans (terms j)))

theorem matching (terms : ∀ i, C.term i = L.term (f i)) {z : Triple}
    (a : Matching L A z) : Matching C A (triple f z) :=
  ⟨consistent terms a.1,consistent terms a.2.1,fun h =>
    congrArg (fun b => b ∘ f) (a.2.2 h)⟩

theorem joint (terms : ∀ i, C.term i = L.term (f i)) {s t : Sample}
    (hs : Consistent L s.2) (ht : Consistent L t.2) (ok : JointFinite L.tests X s t) :
    JointFinite C.tests X (pull f s) (pull f t) := by
  intro I
  apply (ok (I.image f)).mono
  intro m hm
  refine ⟨hm.1,fun i hi => ?_⟩
  rw [tests terms hs,tests terms ht]
  exact hm.2 (f i) (Finset.mem_image_of_mem f hi)

theorem coupling (terms : ∀ i, C.term i = L.term (f i))
    (a : Coupling L ν.toMeasure A π) :
    Coupling C (ν.map (pull f)).toMeasure A (π.map (triple f)) := by
  have h := (triple_continuous f).measurable
  have m := (continuous f).measurable
  constructor
  · rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff h.aemeasurable (measurable_matching C A)).mpr
      (a.matching.mono fun _ => matching terms)
  · rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_first h,← a.left,Measure.map_map m measurable_first]
    rfl
  · rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_second A) h,← a.right,Measure.map_map m (measurable_second A)]
    rfl
  · have e : Law.Orbit.flip A ∘ triple f = triple f ∘ Law.Orbit.flip A := rfl
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (measurable_flip A) h,e,
      ← Measure.map_map h (measurable_flip A),a.swap]

theorem meets (terms : ∀ i, C.term i = L.term (f i))
    (a : Coupling L ν.toMeasure A π) (b : Meets L A π X) :
    Meets C A (π.map (triple f)) X := by
  have hm : MeasurableSet {z : Triple |
      JointFinite C.tests X (Law.Orbit.first z) (second A z)} :=
    (Law.measurable_joint C.measurable_tests X).preimage
      (measurable_first.prodMk (measurable_second A))
  rw [Law.Orbit.Meets,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (triple_continuous f).measurable.aemeasurable hm).mpr
  filter_upwards [a.matching,b] with z hz ok
  exact joint (s := Law.Orbit.first z) (t := second A z) terms hz.1 hz.2.1 ok

end Reindex

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
