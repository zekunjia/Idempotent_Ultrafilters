module

public import Idempotent_Ultrafilters.LawExtraTriple
public import Idempotent_Ultrafilters.AlmostOrder

/-! # One reservoir for every reading of a countable collection of terms -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law.Orbit

open Set Filter MeasureTheory Words
open Selective (IsSelective)
open scoped Classical

variable {p : Ultrafilter ℕ} {μ : ProbabilityMeasure TablePoint}

theorem meets_of_local {L : Set (Shift × Term)} {X : Set ℕ}
    (C : Listing) (A : Mask)
    (left : ∀ i, ((0 : Shift),C.term i) ∈ L)
    (right : ∀ i, (translate A,C.term i) ∈ L)
    (hr : ∀ F : Finset L, ∀ᵐ x ∂μ.val, ∀ b : ℕ, ∃ n ∈ X,
      b < n ∧ ∀ i ∈ F, x ∈ tableTest i.val n) :
    Meets C A (μ.map (observe C A)) X := by
  unfold Meets
  rw [ProbabilityMeasure.toMeasure_map]
  have hm : MeasurableSet {z : Triple | JointFinite C.tests X (first z) (second A z)} :=
    (measurable_joint C.measurable_tests X).preimage
      (measurable_first.prodMk (measurable_second A))
  apply (ae_map_iff (observe_measurable C A).aemeasurable hm).mpr
  let u : ℕ → L := fun i => ⟨_,left i⟩
  let v : ℕ → L := fun i => ⟨_,right i⟩
  apply ae_all_iff.mpr
  intro F
  filter_upwards [hr (F.image u ∪ F.image v)] with x hx
  rw [second_observe]
  intro hf
  obtain ⟨b,hb⟩ := hf.bddAbove
  obtain ⟨n,hn,e,he⟩ := hx b
  apply e.not_ge
  apply hb
  refine ⟨hn,fun i hi => ?_⟩
  have h := C.equation_observe 0 x n i
    (he (u i) (Finset.mem_union_left _ (Finset.mem_image_of_mem u hi)))
  rw [move_zero] at h
  exact ⟨h,C.equation_observe (translate A) x n i
    (he (v i) (Finset.mem_union_right _ (Finset.mem_image_of_mem v hi)))⟩

theorem meets_of_recurs {v : Filter ℕ} (hr : Recurs μ v tableTest)
    (C : Listing) (A : Mask) {X : Set ℕ} (hx : X ∈ v) :
    Meets C A (μ.map (observe C A)) X := by
  apply meets_of_local (L := univ) C A (fun _ => trivial) (fun _ => trivial)
  intro F
  filter_upwards [hr X hx (F.image Subtype.val)] with x h
  intro b
  obtain ⟨n,hn,hb,e⟩ := h b
  exact ⟨n,hn,hb,fun i hi => e i.val (Finset.mem_image_of_mem _ hi)⟩

/-- The countable sets of terms and masks are chosen after the law.
The reservoir is chosen before the enumeration of the terms (which may
contain repetitions). One triple law works for every infinite subset,
not necessarily large in the original ultrafilter. -/
theorem local_reservoir (hp : IsSelective p)
    (hr : Recurs μ (p : Filter ℕ) tableTest) (hi : ∀ a, μ.map (tableAction a) = μ)
    {T : Set Term} (ht : T.Countable) {B : Set Mask} (hb : B.Countable)
    {D : Set ℕ} (hd : D ∈ p) :
    ∃ H ∈ p, H ⊆ D ∧ ∀ C : Listing, range C.term ⊆ T → ∀ A ∈ B,
      let π := μ.map (observe C A)
      Coupling C (μ.val.map C.observe) A π ∧
        ∀ X ⊆ H, X.Infinite → Meets C A π X := by
  let L := insert 0 (translate '' B) ×ˢ T
  have hl : L.Countable := ((hb.image translate).insert _).prod ht
  obtain ⟨H,hH,hsub,m⟩ := hr.thin hp tableTest_measurable hl hd
  refine ⟨H,hH,hsub,fun C hc A ha => ⟨coupling C A hi,fun X hs hx => ?_⟩⟩
  refine meets_of_local (L := L) C A
    (fun i => ⟨mem_insert _ _,hc (mem_range_self i)⟩)
    (fun i => ⟨mem_insert_of_mem _ (mem_image_of_mem translate ha),hc (mem_range_self i)⟩) ?_
  exact fun F => (m X hs hx).mono fun x h => h F

theorem simultaneous_law (hp : IsSelective p) :
    ∃ μ : ProbabilityMeasure TablePoint, Cube.marginal μ Sum.inl = fair ∧
      (∀ a, μ.map (tableAction a) = μ) ∧
      (∀ C : Listing, ∀ A, let π := μ.map (observe C A)
        Coupling C (μ.val.map C.observe) A π ∧ ∀ X ∈ p, Meets C A π X) ∧
      ∀ T : Set Term, T.Countable → ∀ B : Set Mask, B.Countable → ∀ D ∈ p,
        ∃ H ∈ p, H ⊆ D ∧ ∀ C : Listing, range C.term ⊆ T → ∀ A ∈ B,
          ∀ X ⊆ H, X.Infinite → Meets C A (μ.map (observe C A)) X := by
  obtain ⟨μ,hμ,hi,hr⟩ := table_law (v := p) fun _ hx => Forcing.infinite_mem hp.1 hx
  refine ⟨μ,hμ,hi,fun C A => ⟨coupling C A hi,fun _ => meets_of_recurs hr C A⟩,?_⟩
  intro T ht B hb D hd
  obtain ⟨H,hH,hs,m⟩ := local_reservoir hp hr hi ht hb hd
  exact ⟨H,hH,hs,fun C hc A ha => (m C hc A ha).2⟩

end Idempotent_Ultrafilters.Law.Orbit
