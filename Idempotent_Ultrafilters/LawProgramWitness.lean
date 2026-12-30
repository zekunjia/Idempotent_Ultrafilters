module

public import Idempotent_Ultrafilters.LawProgramRegion
public import Idempotent_Ultrafilters.LawProgramIntersection

/-! # Internal simultaneous realizers for the original tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} (d : System N W v R)

set_option synthInstance.maxSize 512

open Rel.Profile.Tag

def LocalPairs (W : Set V) (R : Set ℕ) (T : Law.Tests) (ν : ProbabilityMeasure Law.Sample) :=
  ∀ L : Set Law.Sample, Sample.BorelCode W L → 1 / 2 < ν.toMeasure.real L →
    ∀ A ∈ reals W, ∀ X ∈ reals W, X ⊆ R → X.Infinite →
      ∃ z ∈ L, raw z ∈ reals W ∧ ∃ t ∈ L, raw t ∈ reals W ∧
        Arrays.mask A = symmDiff (support z.1) (support t.1) ∧
          ∃ Y ∈ reals W, Y ⊆ X ∧ Y.Infinite ∧ Law.Realizes T z Y ∧ Law.Realizes T t Y

/-- First intersect with the conull set where the direct and addressed
tests agree. Thus reflection of the witness preserves the *direct*
tests, not just some almost-everywhere version of them. -/
theorem reflect_pairs (h : TransitiveZF W) (dc : DependentChoice W)
    {T : Law.Tests} {ν : ProbabilityMeasure Law.Sample} {u : Set ℕ} {f : ℕ → ℕ}
    (mu : u ∈ reals W) (mf : MapCode W f) (big : ν.toMeasure (Sample.region u) = 1)
    (same : ∀ z ∈ Sample.region u, ∀ i m, T i z m = Rel.Profile.Tag.reading f i z m)
    (paired : ∀ A ∈ reals W, ∀ X ∈ reals W, X ⊆ R → X.Infinite →
      Law.Coupled ν.toMeasure (Law.Paired T (Arrays.mask A) X)) :
    LocalPairs W R T ν := by
  intro L c mass A ma X mx sub xi
  have mr := (Sample.region_gdelta u).measurableSet
  have ae : ∀ᵐ z ∂ν.toMeasure, z ∈ Sample.region u := (mem_ae_iff_prob_eq_one mr).mpr big
  have q : L ∩ Sample.region u =ᵐ[ν.toMeasure] L := ae.mono fun z hz =>
    and_iff_left hz
  have hi := mass
  rw [← measureReal_congr q] at hi
  obtain ⟨z,⟨zl,zu⟩,mz,t,⟨tl,tu⟩,mt,eq,Y,my,sy,inf,a,b⟩ :=
    (c.1.inter_region h mu).witness h dc ma mx mf (paired A ma X mx sub xi)
      (ae.mono same) (c.measurable.inter mr) hi
  refine ⟨z,zl,mz,t,tl,mt,eq,Y,my,sy,inf,?_,?_⟩
  · exact Rel.Profile.Tag.agrees (fun i m _ => (same z zu i m).symm) a
  · exact Rel.Profile.Tag.agrees (fun i m _ => (same t tu i m).symm) b

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
