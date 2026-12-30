module

public import Idempotent_Ultrafilters.LawExtraTriple

/-! # From an arbitrary paired witness to an exchangeable triple law -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law.Orbit

open Set Filter MeasureTheory Words
open scoped Classical ENNReal

theorem first_flip (A : Mask) : first ∘ flip A = second A := rfl

theorem second_flip (A : Mask) : second A ∘ flip A = first := by
  funext z
  refine Prod.ext (funext fun i => ?_) rfl
  simp [flip,first,second]

theorem flip_flip (A : Mask) : flip A ∘ flip A = id := by
  funext z
  exact Prod.ext (congrArg (fun p : Sample => p.1) (congrFun (second_flip A) z)) rfl

private theorem half_double (ν : Measure Sample) : (2 : ℝ≥0∞)⁻¹ • (ν + ν) = ν := by
  rw [← two_smul ℝ≥0∞ ν,smul_smul,ENNReal.inv_mul_cancel (by simp) (by simp),one_smul]

private theorem symmetrize {C : Listing} {A : Mask} {X : Set ℕ} {ν : Measure Sample}
    {μ₀ : Measure Triple} [IsProbabilityMeasure μ₀]
    (left : μ₀.map first = ν) (right : μ₀.map (second A) = ν)
    (match₀ : ∀ᵐ z ∂μ₀, Matching C A z)
    (joint : ∀ᵐ z ∂μ₀, JointFinite C.tests X (first z) (second A z)) :
    ∃ π : ProbabilityMeasure Triple, Coupling C ν A π ∧ Meets C A π X := by
  let μ₁ := μ₀.map (flip A)
  let π := (2 : ℝ≥0∞)⁻¹ • (μ₀ + μ₁)
  have prob : IsProbabilityMeasure π := by
    constructor
    unfold π
    rw [smul_apply,add_apply]
    unfold μ₁
    rw [Measure.map_apply (measurable_flip _) MeasurableSet.univ,preimage_univ,measure_univ,
      smul_eq_mul,one_add_one_eq_two,ENNReal.inv_mul_cancel (by simp) (by simp)]
  have invariant {P : Triple → Prop} (hm : MeasurableSet {z | P z})
      (a : ∀ z, P z → P (flip A z)) (b : ∀ᵐ z ∂μ₀, P z) : ∀ᵐ z ∂π, P z :=
    Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨b,
      (ae_map_iff (measurable_flip _).aemeasurable hm).mpr (b.mono a)⟩) _
  refine ⟨⟨π,prob⟩,⟨?_,?_,?_,?_⟩,?_⟩
  · apply invariant (measurable_matching C A) _ match₀
    exact fun _ e => ⟨e.2.1,e.1,fun h => (e.2.2 h).symm⟩
  · change π.map first = ν
    unfold π μ₁
    rw [Measure.map_smul _ measurable_first.aemeasurable,Measure.map_add _ _ measurable_first,
      Measure.map_map measurable_first (measurable_flip _),first_flip,left,right,half_double]
  · change π.map (second A) = ν
    unfold π μ₁
    rw [Measure.map_smul _ (measurable_second _).aemeasurable,
      Measure.map_add _ _ (measurable_second _),
      Measure.map_map (measurable_second _) (measurable_flip _),second_flip,left,right,half_double]
  · change π.map (flip A) = π
    unfold π μ₁
    rw [Measure.map_smul _ (measurable_flip _).aemeasurable,
      Measure.map_add _ _ (measurable_flip _),
      Measure.map_map (measurable_flip _) (measurable_flip _),flip_flip,Measure.map_id,add_comm]
  · have hm : MeasurableSet {z : Triple | JointFinite C.tests X (first z) (second A z)} :=
      (measurable_joint C.measurable_tests X).preimage
        (measurable_first.prodMk (measurable_second A))
    apply invariant hm _ joint
    intro z hz
    rw [show second A (flip A z) = first z from congrFun (second_flip A) z]
    obtain ⟨Y,hy,h₁,h₂⟩ := simultaneous_iff.mpr hz
    exact simultaneous_iff.mp ⟨Y,hy,h₂,h₁⟩

noncomputable def assemble (A : Mask) (z : Sample × Sample) : Triple :=
  (z.1.1,z.1.2,if A = ∅ then z.1.2 else z.2.2)

theorem measurable_assemble (A : Mask) : Measurable (assemble A) := by
  unfold assemble
  refine measurable_fst.fst.prodMk (measurable_fst.snd.prodMk ?_)
  by_cases h : A = ∅
  · simp only [h,ite_true]
    exact measurable_fst.snd
  · simp only [ite_eq_right h]
    exact measurable_snd.snd

theorem second_assemble {A : Mask} {s t : Sample}
    (h : A = symmDiff (support s.1) (support t.1)) :
    second A (assemble A (s,t)) = if A = ∅ then s else t := by
  by_cases e : A = ∅
  · simp [e,second,assemble,bits]
  rw [ite_eq_right e]
  refine Prod.ext (funext fun i => ?_) (ite_eq_right e)
  have h' : (s.1 i ^^ t.1 i) = bits A i := by
    have he := support_pairBits (m := Prod.fst) s t s.2
    rw [← h] at he
    exact congrFun ((bits_support _).symm.trans (congrArg bits he)) i
  change (s.1 i ^^ bits A i) = t.1 i
  rw [← h']
  simp

theorem assemble_spec {C : Listing} {A : Mask} {X : Set ℕ} {ν : Measure Sample}
    {κ : Measure (Sample × Sample)} (hc : ∀ᵐ s ∂ν, Consistent C s.2)
    (l : κ.map Prod.fst = ν) (r : κ.map Prod.snd = ν)
    (h : ∀ᵐ z ∂κ, Paired C.tests A X z.1 z.2) :
    let μ := κ.map (assemble A)
    μ.map first = ν ∧ μ.map (second A) = ν ∧ (∀ᵐ z ∂μ, Matching C A z) ∧
      ∀ᵐ z ∂μ, JointFinite C.tests X (first z) (second A z) := by
  let μ₀ := κ.map (assemble A)
  have ma := measurable_assemble A
  have hc₁ := ae_of_ae_map measurable_fst.aemeasurable (l.symm ▸ hc :
    ∀ᵐ s ∂κ.map Prod.fst, Consistent C s.2)
  have hc₂ := ae_of_ae_map measurable_snd.aemeasurable (r.symm ▸ hc :
    ∀ᵐ s ∂κ.map Prod.snd, Consistent C s.2)
  refine show μ₀.map first = ν ∧ _ from ⟨?_,?_,?_,?_⟩
  · unfold μ₀
    rw [Measure.map_map measurable_first ma]
    exact l
  · have eq : second A ∘ assemble A =ᵐ[κ]
        (fun z => if A = ∅ then z.1 else z.2) :=
      h.mono fun _ e => second_assemble e.1
    rw [Measure.map_map (measurable_second _) ma,Measure.map_congr eq]
    by_cases e : A = ∅
    · simp only [e,ite_true]
      exact l
    · simp only [ite_eq_right e]
      exact r
  · apply (ae_map_iff ma.aemeasurable (measurable_matching C A)).mpr
    filter_upwards [hc₁,hc₂] with z h₁ h₂
    by_cases e : A = ∅
    · simp only [Matching,assemble,e,ite_true]
      exact ⟨h₁,h₁,fun _ => trivial⟩
    · simp only [Matching,assemble,ite_eq_right e]
      exact ⟨h₁,h₂,fun h => (e h).elim⟩
  · have hm : MeasurableSet {z : Triple | JointFinite C.tests X (first z) (second A z)} :=
      (measurable_joint C.measurable_tests X).preimage
        (measurable_first.prodMk (measurable_second A))
    apply (ae_map_iff ma.aemeasurable hm).mpr
    filter_upwards [h] with z e
    rcases z with ⟨s,t⟩
    rw [second_assemble e.1]
    split
    · obtain ⟨Y,hy,hs,_⟩ := simultaneous_iff.mpr e.2
      exact simultaneous_iff.mp ⟨Y,hy,hs,hs⟩
    · exact e.2

/-- For a marginal supported on consistent profiles, the apparently stronger
symmetric triple formulation does not change the solvability question. -/
theorem exact_iff {C : Listing} {A : Mask} {X : Set ℕ} {ν : Measure Sample}
    (hc : ∀ᵐ s ∂ν, Consistent C s.2) :
    (∃ π : ProbabilityMeasure Triple, Coupling C ν A π ∧ Meets C A π X) ↔
      Coupled ν (Paired C.tests A X) := by
  refine ⟨fun ⟨_,h,e⟩ => h.coupled e,?_⟩
  rintro ⟨κ,hκ,l,r,h⟩
  let μ₀ := κ.map (assemble A)
  have ma := measurable_assemble A
  have prob : IsProbabilityMeasure μ₀ := ⟨by
    unfold μ₀
    rw [Measure.map_apply ma MeasurableSet.univ,preimage_univ,measure_univ]⟩
  obtain ⟨left,right,agree,joint⟩ := assemble_spec hc l r h
  exact symmetrize (μ₀ := μ₀) left right agree joint

end Idempotent_Ultrafilters.Law.Orbit
