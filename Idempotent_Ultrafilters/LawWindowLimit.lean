module

public import Idempotent_Ultrafilters.LawWindowGraph

/-! # Gluing finite windows with Borel tests and a varying translating mask -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law.Orbit

open MeasureTheory Filter Set Words
open scoped Classical Topology symmDiff

variable {T : Tests} {ν : ProbabilityMeasure Sample} {X : Set ℕ}
  {c : Word ↪ ℕ} {u : ℕ → ℕ} {A : Mask}

set_option synthInstance.maxSize 512

private theorem lower_bound {ι : Type*} {P : ι → Joint Decorated Decorated}
    {l : Filter ι} [l.NeBot] {π : Joint Decorated Decorated}
    (hlt : Tendsto P l (𝓝 π)) {S : Set (Decorated × Decorated)} (hs : IsClosed S)
    {b : ℝ} (hb : ∀ᶠ i in l, b ≤ (P i).toMeasure.real S) :
    b ≤ π.toMeasure.real S := by
  by_contra! h
  have ht : ∀ᶠ i in l, 1 - b < (P i).toMeasure.real Sᶜ := by
    apply open_eventually_gt hlt hs.isOpen_compl
    rw [measureReal_compl hs.measurableSet]
    simpa [measureReal_def] using h
  obtain ⟨i,hi,e⟩ := (ht.and hb).exists
  rw [measureReal_compl hs.measurableSet] at hi
  apply hi.not_ge
  exact sub_le_sub (by simp [measureReal_def]) e

/-- Large probability for a sequence of growing finite demands implies
recurrence almost surely, with no independence hypotheses. -/
theorem windows_joint (ht : ∀ i n, Measurable (fun s => T i s n))
    {κ : ProbabilityMeasure (Sample × Sample)}
    (h : ∀ k : ℕ, 1 - 1 / ((k : ℝ) + 1) ≤
      κ.toMeasure.real {z | Window T X k (u k) z.1 z.2}) :
    ∀ᵐ z ∂κ.toMeasure, JointFinite T X z.1 z.2 := by
  have eq (k) : MeasurableSet {z : Sample × Sample | Window T X k (u k) z.1 z.2} :=
    (closed_demand X k (u k)).measurableSet.preimage (measurable_liftPair ht)
  have later (b : ℕ) :
      ∀ᵐ z ∂κ.toMeasure, ∃ k > b, Window T X k (u k) z.1 z.2 := by
    apply ae_iff.mpr
    apply (measureReal_eq_zero_iff).mp
    by_contra hne
    have pos := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    obtain ⟨r,hr⟩ := exists_nat_one_div_lt pos
    let k := max r (b+1)
    have rk : (r : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      exact add_le_add_left (Nat.cast_le.mpr (le_max_left _ _)) _
    have small := lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) rk) hr
    have bk : b < k := Nat.lt_of_succ_le (le_max_right _ _)
    apply small.not_ge
    refine (measureReal_mono (μ := κ.toMeasure)
      (s₁ := {z : Sample × Sample | ¬ ∃ k > b, Window T X k (u k) z.1 z.2})
      (s₂ := {z : Sample × Sample | Window T X k (u k) z.1 z.2}ᶜ)
      (fun _ e f => e ⟨k,bk,f⟩)).trans ?_
    rw [measureReal_compl (eq k)]
    have tot : κ.toMeasure.real univ = 1 := by simp [measureReal_def]
    linarith [h k]
  filter_upwards [ae_all_iff.mpr later] with z hz
  intro L fin
  obtain ⟨b,hb⟩ := fin.bddAbove
  obtain ⟨k,lk,m,_,km,mx,em⟩ := hz (max b (L.sup id))
  have e : ∀ i ∈ L, i < k := fun i hi =>
    lt_of_le_of_lt ((Finset.le_sup (f := id) hi).trans (le_max_right _ _)) lk
  have mb := hb (show m ∈ _ from ⟨mx,fun i hi => em i (e i hi)⟩)
  exact (lt_of_le_of_lt (le_max_left _ _) lk).not_ge (km.trans mb)


/-- One common marginal contains the observation and its array of row
values. The test functions need not yet be identified to take limits. -/
def Fulfilled (ρ : ProbabilityMeasure Decorated) (A : Mask) (X : Set ℕ)
    (u : ℕ → ℕ) (π : Joint Decorated Decorated) :=
  π.map Prod.fst = ρ ∧ π.map Prod.snd = ρ ∧
    (∀ i, ∀ᵐ z ∂π.toMeasure, z ∈ atMask A i) ∧
    ∀ k : ℕ, 1 - 1 / ((k : ℝ) + 1) ≤ π.toMeasure.real (demand X k (u k))

def PartialPairs (ρ : ProbabilityMeasure Decorated) (A : Mask) (X : Set ℕ)
    (c : Word ↪ ℕ) (u : ℕ → ℕ) :=
  ∀ n, ∃ π : Joint Decorated Decorated, π.map Prod.fst = ρ ∧ π.map Prod.snd = ρ ∧
    (∀ i, c i < n → ∀ᵐ z ∂π.toMeasure, z ∈ atMask A i) ∧
    ∀ k < n, 1 - 1 / ((k : ℝ) + 1) ≤ π.toMeasure.real (demand X k (u k))

theorem Fulfilled.limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {P : ι → Joint Decorated Decorated} {π : Joint Decorated Decorated}
    {ρ : ProbabilityMeasure Decorated} (hπ : Tendsto P l (𝓝 π))
    (left : ∀ᶠ n in l, (P n).map Prod.fst = ρ)
    (right : ∀ᶠ n in l, (P n).map Prod.snd = ρ)
    (xor_mass : ∀ i, ∀ᶠ n in l, ∀ᵐ z ∂(P n).toMeasure, z ∈ atMask A i)
    (chance : ∀ k : ℕ, ∀ᶠ n in l,
      1 - 1 / ((k : ℝ) + 1) ≤ (P n).toMeasure.real (demand X k (u k))) :
    Fulfilled ρ A X u π := by
  have lπ : π.map Prod.fst = ρ := extends_limit hπ left
  have rπ : π.map Prod.snd = ρ :=
    tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P π hπ continuous_snd)
      (tendsto_const_nhds.congr' (right.mono fun _ e => e.symm))
  have masks (i : Word) : ∀ᵐ z ∂π.toMeasure, z ∈ atMask A i := by
    have bad : (π : Measure (Decorated × Decorated)).real (atMask A i)ᶜ ≤ 0 := by
      rw [measureReal_compl (closed_atMask _ _).measurableSet]
      have ht : π.toMeasure.real univ = 1 := by simp [measureReal_def]
      rw [ht]
      apply sub_nonpos.mpr
      apply lower_bound hπ (closed_atMask _ _)
      filter_upwards [xor_mass i] with n event
      have he := measure_of_measure_compl_eq_zero (μ := (P n).toMeasure)
        (s := atMask A i) (ae_iff.mp event)
      rw [measureReal_def,he,measure_univ]
      simp
    exact ae_iff.mpr ((measureReal_eq_zero_iff).mp (le_antisymm bad measureReal_nonneg))
  refine ⟨lπ,rπ,masks,fun k => ?_⟩
  apply lower_bound hπ (closed_demand _ _ _)
  exact chance k

theorem PartialPairs.glue {ρ : ProbabilityMeasure Decorated} (h : PartialPairs ρ A X c u) :
    ∃ π, Fulfilled ρ A X u π := by
  choose P left right xor_mass chance using h
  obtain ⟨l,π,hl,le,hπ⟩ := limit_law P
  exact ⟨π,Fulfilled.limit hπ (.of_forall left) (.of_forall right)
    (fun i => ((eventually_gt_atTop (c i)).filter_mono le).mono fun n hn => xor_mass n i hn)
    (fun k => ((eventually_gt_atTop k).filter_mono le).mono fun n hn => chance n k hn)⟩

theorem Fulfilled.project {π : Joint Decorated Decorated}
    (h : Fulfilled (ν.map (decorate T)) A X u π)
    (ht : ∀ i n, Measurable (fun s => T i s n)) :
    (π.map forget).toMeasure.map Prod.fst = ν.val ∧
    (π.map forget).toMeasure.map Prod.snd = ν.val ∧
    ∀ᵐ z ∂(π.map forget).toMeasure, Paired T A X z.1 z.2 := by
  obtain ⟨lπ,rπ,masks,chance⟩ := h
  let f := liftPair T
  have fmeas : Measurable f := measurable_liftPair ht
  obtain ⟨ml,mr,e⟩ := project_joint ht lπ rπ
  let μ := π.map forget
  have eμ : μ.toMeasure.map f = π.toMeasure := e
  have window (k : ℕ) :
      1 - 1 / ((k : ℝ) + 1) ≤ μ.toMeasure.real {z | Window T X k (u k) z.1 z.2} := by
    have hm := (closed_demand X k (u k)).measurableSet
    change _ ≤ μ.toMeasure.real (f ⁻¹' demand X k (u k))
    rw [measureReal_def,← Measure.map_apply fmeas hm,eμ]
    exact chance k
  have shift : ∀ᵐ z ∂μ.toMeasure, A = support z.1.1 ∆ support z.2.1 := by
    have hit := ae_all_iff.mpr masks
    rw [← eμ] at hit
    filter_upwards [ae_of_ae_map fmeas.aemeasurable hit] with z hz
    exact Set.ext fun i => ((atMask_iff A i (f z)).mp (hz i)).symm
  exact ⟨ml,mr,shift.and (windows_joint ht window)⟩

theorem Fulfilled.coupled {π : Joint Decorated Decorated}
    (h : Fulfilled (ν.map (decorate T)) A X u π)
    (ht : ∀ i n, Measurable (fun s => T i s n)) :
    Coupled ν.val (Paired T A X) := by
  exact ⟨_,(π.map forget).property,h.project ht⟩

theorem Feasible.partialPairs (h : Feasible T ν A X c u)
    (ht : ∀ i n, Measurable (fun s => T i s n)) :
    PartialPairs (ν.map (decorate T)) A X c u := by
  choose g eg κ left right xor_mass chance using h
  let f := liftPair T
  let P (n : ℕ) := (κ n).map f
  let ρ := ν.map (decorate T)
  have fmeas : Measurable f := measurable_liftPair ht
  have marginal (n : ℕ) {a : Decorated × Decorated → Decorated} {b : Sample × Sample → Sample}
      (ma : Measurable a) (mb : Measurable b) (e : a ∘ f = decorate T ∘ b)
      (eq : (κ n).val.map b = ν.val) : (P n).map a = ρ := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((κ n).val.map f).map a = ν.val.map (decorate T)
    rw [Measure.map_map ma fmeas,e,← Measure.map_map (measurable_decorate ht) mb,eq]
  intro n
  refine ⟨P n,marginal n measurable_fst measurable_fst rfl (left n),
    marginal n measurable_snd measurable_snd rfl (right n),fun i hn => ?_,fun k hn => ?_⟩
  · apply (ae_map_iff fmeas.aemeasurable (closed_atMask _ _).measurableSet).mpr
    filter_upwards [xor_mass n] with z hz
    apply (atMask_iff A i _).mpr
    change i ∈ support z.1.1 ∆ support z.2.1 ↔ i ∈ A
    rw [← hz,eg n i hn]
  · change _ ≤ ((κ n).val.map f).real (demand X k (u k))
    rw [measureReal_def,Measure.map_apply fmeas (closed_demand _ _ _).measurableSet]
    exact chance n k hn

theorem Feasible.coupled (h : Feasible T ν A X c u)
    (ht : ∀ i n, Measurable (fun s => T i s n)) :
    Coupled ν.val (Paired T A X) :=
  let ⟨_,hp⟩ := (h.partialPairs ht).glue
  hp.coupled ht

theorem Feasible.triple {C : Listing} (h : Feasible C.tests ν A X c u)
    (hc : ∀ᵐ s ∂ν.val, Consistent C s.2) :
    ∃ π : ProbabilityMeasure Triple, Coupling C ν.val A π ∧ Meets C A π X :=
  (exact_iff hc).mpr (h.coupled C.measurable_tests)

end Idempotent_Ultrafilters.Law.Orbit
