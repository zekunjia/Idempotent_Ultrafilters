module

public import Idempotent_Ultrafilters.LawInternalWitnessPair
public import Idempotent_Ultrafilters.MassTagBridge

/-! # Reflecting a pair in a large positive-coded sample set -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample

open ForcingName Set Words MeasureTheory Filter Rel.Profile.Tag

variable {W : Set V} {A X : Set ℕ} {f : ℕ → ℕ}
  {K : Set Law.Sample} {T : Law.Tests} {ν : Measure Law.Sample}

theorem PositiveCode.witness (c : PositiveCode W K)
    (h : TransitiveZF W) (dc : DependentChoice W)
    (ma : A ∈ reals W) (mx : X ∈ reals W) (mf : MapCode W f)
    (paired : Law.Coupled ν (Law.Paired T (Arrays.mask A) X))
    (tr : ∀ᵐ z ∂ν, ∀ i m, T i z m = reading f i z m)
    (m : MeasurableSet K) (large : 1 / 2 < ν.real K) :
    ∃ z ∈ K, raw z ∈ reals W ∧ ∃ t ∈ K, raw t ∈ reals W ∧
      Arrays.mask A = symmDiff (support z.1) (support t.1) ∧
      ∃ Y ∈ reals W, Y ⊆ X ∧ Y.Infinite ∧ Law.Realizes (reading f) z Y ∧
        Law.Realizes (reading f) t Y := by
  obtain ⟨z,hz,t,ht,p,j⟩ := (transfer_coupling tr paired).same_set m large
  obtain ⟨u,s,r,q⟩ := Law.simultaneous_iff.mpr j
  have jt := Law.simultaneous_iff.mp ⟨u,s,(realizes_iff f).mp r,(realizes_iff f).mp q⟩
  obtain ⟨a,ha,ia,b,hb,ib,eq,joint⟩ := Joint.pair h dc c ma mx mf hz ht ⟨p,jt⟩
  obtain ⟨Y,my,sub,l,g⟩ := (Joint.rows h mf ia).common (Joint.rows h mf ib) h mx joint
  exact ⟨a,ha,ia,b,hb,ib,eq,Y,my,sub,l.1,l,g⟩

end Idempotent_Ultrafilters.Universe.Sample
