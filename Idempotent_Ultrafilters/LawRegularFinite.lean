module

public import Idempotent_Ultrafilters.LawRegularCode

/-!
# Atomic approximations to a prescribed law

The finite pushforward requires no internal indexing of the sample
points. It suffices that each individual atom and its weight are
available in the ground model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Mass MeasureTheory Set
open scoped Classical

variable {M : Set V} {X : V}

theorem Mass.Charge.finite_image {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (h : TransitiveZF M) (mx : X ∈ M)
    (μ : Measure ι) [IsProbabilityMeasure μ] (f : ι → V) (hf : ∀ i, f i ∈ X)
    (hc : ∀ i, ∀ k, Cut M (fun _ : Env k => μ.real {i})) :
    Charge M X (fun A => μ.real {i | f i ∈ A}) := by
  have le (A : V) : μ.real {i | f i ∈ A} ≤ 1 :=
    (measureReal_mono (μ := μ) (subset_univ _)).trans_eq probReal_univ
  have all : {i | f i ∈ X} = Set.univ := Set.eq_univ_of_forall hf
  refine ⟨?_,fun A _ => ⟨measureReal_nonneg,le A⟩,by rw [all,probReal_univ],?_,?_⟩
  · intro k a ha
    let S (i : ι) (v : Env k) := if f i ∈ a v then μ.real {i} else 0
    have coded (i : ι) : Cut M (S i) := by
      refine ⟨fun _ _ => by unfold S; split; exact measureReal_nonneg; exact le_rfl,?_⟩
      intro l σ r s hr hs
      have u : Term M (fun _ : Env l => f i) := Term.param (h.transitive mx (hf i))
      apply ((u.mem (ha.reindex σ)).and ((hc i k).lower σ hr hs)).congr
      intro v _
      unfold S
      by_cases e : f i ∈ a (v ∘ σ)
      · simp [e]
      · have nn : 0 ≤ frac (r v) (s v) := by unfold frac; positivity
        simp [e,nn.not_gt]
    have sum (F : Finset ι) : Cut M (fun v => ∑ i ∈ F, S i v) := by
      induction F using Finset.induction_on with
      | empty => simpa using (Cut.zero (k := k) h)
      | @insert i F hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (coded i).add ih h
    have eq : (fun v => μ.real {i | f i ∈ a v}) =
        (fun v => ∑ i : ι, S i v) := by
      funext v
      simp only [S,← Finset.sum_filter,sum_measureReal_singleton]
      congr 1
      ext i
      simp
    rw [eq]
    exact sum Finset.univ
  · intro A _
    simp only [ZFSet.mem_inter,hf,and_true]
  · intro A _ B _ d
    have eq : {i | f i ∈ A ∪ B} = {i | f i ∈ A} ∪ {i | f i ∈ B} := by
      ext i
      exact ZFSet.mem_union
    rw [eq]
    exact measureReal_union (disjoint_left.mpr fun i e => d (f i) e) (to_countable _).measurableSet

end Idempotent_Ultrafilters.Universe
