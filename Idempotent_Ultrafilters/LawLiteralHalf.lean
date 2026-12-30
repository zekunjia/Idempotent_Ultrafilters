module

public import Idempotent_Ultrafilters.LawLiteralCore

/-! # Half bound for compact signed sets in the original test coordinates -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace System

open Rel.Profile.Tag Idempotent_Ultrafilters.Universe.Dyadic

variable {M D : Set V} {K : V} {G : Set (P K)} {C : Listing}
  {ν : ProbabilityMeasure Law.Sample} {u : Set ℕ} {F : Words.Family} {f : ℕ → ℕ}
  {J : Bool → Mixed.Family}

def Signs (W : Set V) (T : Law.Tests) (J : Bool → Mixed.Family) (F : Words.Family) :=
  ∀ b, ∀ z, raw z ∈ J b → ∀ Y ∈ reals W, Law.Realizes T z Y →
    SoundOn F (support z.1) b Y

theorem original_half (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (mr : R ∈ reals W) (ri : R.Infinite)
    (t : TestLaw W N K R C ν)
    (mu : u ∈ reals W) (mf : MapCode W f)
    (big : ν.toMeasure (Sample.region u) = 1)
    (eq : ∀ z ∈ Sample.region u, ∀ i k, C.tests i z k = Rel.Profile.Tag.reading f i z k)
    (int : Arrays.Internal W F)
    (tot : Arrays.Total W F) (co : Coherent F)
    (cl : ∀ b, Dyadic.Closed W (J b))
    (sound : Signs W C.tests J F) (ext : W = (site h e.height).ext G) :
    ν.toMeasure.real (combined J) ≤ 1 / 2 := by
  subst W
  have hw := (site h e.height).generic_extension h hg
  have cw : ((site h e.height).ext G).Countable := ((site h e.height).names_countable hm).image _
  have aw := (models e h hc hg).choice
  by_contra! hi
  obtain ⟨L,hl,sub,large⟩ := region_core e h hm hc hg
    (sub_pos.mpr hi) mu t.coded big
  have ok : Correct ((site h e.height).ext G) f (fun b => J b ∩ L) F := by
    intro b z hz Y my a
    exact sound b z hz.1 Y my (Rel.Profile.Tag.agrees (fun i k _ => (eq z (sub z hz.2) i k).symm) a)
  have ae : ∀ᵐ z ∂ν.toMeasure, z ∈ Sample.region u := (mem_ae_iff_prob_eq_one (μ := ν.toMeasure)
    (Sample.region_gdelta u).measurableSet).mpr big
  have bound := ok.half hw cw aw mf int tot co mr ri (fun b => (cl b).inter hl hw)
    (ae.mono eq) (t.coupled hw)
  have inter : combined (fun b => J b ∩ L) = combined J ∩ samples (weave numbers) L := by
    unfold combined samples
    rw [(cl false).body_inter hl hw aw,(cl true).body_inter hl hw aw,
      preimage_inter,preimage_inter,union_inter_distrib_right]
  rw [inter] at bound
  have sum := measureReal_union_add_inter (μ := ν.toMeasure) (s := combined J)
    (samples_compact (weave numbers) L).measurableSet
  have up := measureReal_mono (μ := ν.toMeasure)
    (subset_univ (combined J ∪ samples (weave numbers) L))
  rw [probReal_univ] at up
  linarith

end System

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
