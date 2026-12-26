module

public import Idempotent_Ultrafilters.SampleGenericAntichain
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# From event weights to generic filters almost surely

Only the weights of the ground maximal antichains are constrained.
The individual events need not be disjoint on the nose when conditions
are incompatible, and the order is required to give containment only
up to null sets. The countability assumption is external.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName MeasureTheory Set

variable {M : Set V} {I : Type} [Preorder I] {Λ : Type*} [MeasurableSpace Λ]

/-- A weight criterion on coded antichains. No genericity hypothesis
on the samples, and no quantification over arbitrary dense sets. -/
structure FullWeights (S : Site M I) (ν : Measure Λ) (E : I → Set Λ) : Prop where
  measurable : ∀ p, NullMeasurableSet (E p) ν
  order : ∀ p q : I, p ≤ q → E p ≤ᵐ[ν] E q
  disjoint : ∀ p q : I, ¬ Together p q → AEDisjoint ν (E p) (E q)
  mass : ∀ A : Set I, S.MaximalFamily A → 1 ≤ ∑' p : A, ν (E p.val)

namespace FullWeights

variable {S : Site M I} {ν : Measure Λ} [IsProbabilityMeasure ν] {E : I → Set Λ}
    (w : S.FullWeights ν E)

include w

theorem meet [Countable I] {A : Set I} (ha : S.MaximalFamily A) :
    ∀ᵐ s ∂ν, ∃ p ∈ A, s ∈ E p := by
  have hm (p : A) := w.measurable p.val
  have prob : ν (⋃ p : A, E p.val) = 1 := by
    apply le_antisymm prob_le_one
    rw [measure_iUnion₀ _ hm]
    · exact w.mass A ha
    · intro p q ne
      exact w.disjoint _ _ (ha.apart p.property q.property (fun eq => ne (Subtype.ext eq)))
  have cover : ∀ᵐ s ∂ν, s ∈ ⋃ p : A, E p.val :=
    (mem_ae_iff_prob_eq_one₀ (NullMeasurableSet.iUnion hm)).mpr prob
  filter_upwards [cover] with s hs
  obtain ⟨p,hp⟩ := mem_iUnion.mp hs
  exact ⟨p,p.property,hp⟩

theorem generic (h : TransitiveZF M) (hc : InternalChoice M) (hm : M.Countable) :
    ∀ᵐ s ∂ν, S.GroundGeneric {p | s ∈ E p} := by
  let : Countable I := S.countable h hm
  let : Countable M := hm.to_subtype
  have up : ∀ᵐ s ∂ν, ∀ p q : I, s ∈ E p → p ≤ q → s ∈ E q := by
    apply ae_all_iff.mpr
    intro p
    apply ae_all_iff.mpr
    intro q
    by_cases le : p ≤ q
    · filter_upwards [w.order p q le] with s hs using fun hp _ => hs hp
    · exact Filter.Eventually.of_forall fun _ _ e => (le e).elim
  have ok : ∀ᵐ s ∂ν, ∀ p q : I, s ∈ E p → s ∈ E q → Together p q := by
    apply ae_all_iff.mpr
    intro p
    apply ae_all_iff.mpr
    intro q
    by_cases co : Together p q
    · exact Filter.Eventually.of_forall fun _ _ _ => co
    have dis : ∀ᵐ s ∂ν, s ∉ E p ∩ E q := by
      rw [ae_iff]
      simpa only [not_not,ofPred_mem_eq] using (w.disjoint p q co).eq
    filter_upwards [dis] with s hs using fun hp hq => (hs ⟨hp,hq⟩).elim
  have hit : ∀ᵐ s ∂ν, ∀ t : M, Dense {p | S.code p ∈ t.val} →
      ∃ p : I, s ∈ E p ∧ S.code p ∈ t.val := by
    apply ae_all_iff.mpr
    intro t
    by_cases den : Dense {p | S.code p ∈ t.val}
    · obtain ⟨A,sa,ha⟩ := S.maximal_inside h hc ⟨_,t.property,fun _ => Iff.rfl⟩ den
      filter_upwards [w.meet ha] with s hs
      obtain ⟨p,hp,hp'⟩ := hs
      exact fun _ => ⟨p,hp',sa hp⟩
    · exact Filter.Eventually.of_forall fun _ e => (den e).elim
  filter_upwards [up,ok,hit] with s u c d
  exact S.generic_of_hits h u c (fun t ht => d ⟨t,ht⟩)

end FullWeights

end Idempotent_Ultrafilters.Universe.Site
