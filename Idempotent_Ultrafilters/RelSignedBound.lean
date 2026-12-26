module

public import Idempotent_Ultrafilters.RelSignedPair

/-! # Half-measure bound from internally total arrays -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName Set

open Words Analytic
open scoped symmDiff Classical

variable {M : Set V} {F : Words.Family} {K : Bool → V}
  {A B D R S X Y : Set ℕ} {b c : Bool}

open MeasureTheory Law

variable {T : Tests} {s t : Sample}

/-- No measurable set lying inside the two closed sign traces may
have more than half the mass. Neither the probability measure nor
the family of test functions has to be a point of the model. -/
theorem ArraySound.half (u : ArraySound M K F)
    (h : TransitiveZF M) (hm : M.Countable) (hc : InternalChoice M)
    (int : Arrays.Internal M F) (tot : Arrays.Total M F) (co : Coherent F)
    (md : D ∈ reals M) (di : D.Infinite) (mk : ∀ b, K b ∈ M) (cl : ∀ b, Closed M K b)
    {ν : Measure Sample} [IsProbabilityMeasure ν]
    (paired : ∀ A ∈ reals M, ∀ X ∈ reals M, X ⊆ D → X.Infinite →
      Coupled ν (Law.Paired T (Arrays.mask A) X))
    {L : Set Sample} (ml : MeasurableSet L) (tr : ∀ z ∈ L, Traced M K T z) :
    ν.real L ≤ 1 / 2 := by
  by_contra! high
  apply u.no_hits h hm hc int tot co md di mk cl
  intro A ma X mx sub xi
  obtain ⟨s,hs,t,ht,p⟩ := (paired A ma X mx sub xi).same_set ml high
  exact (tr s hs).hit (tr t ht) h hc mk cl ma mx p

end Idempotent_Ultrafilters.Universe.Rel.Profile
