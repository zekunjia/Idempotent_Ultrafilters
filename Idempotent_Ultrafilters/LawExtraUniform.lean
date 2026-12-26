module

public import Idempotent_Ultrafilters.SelectiveTransfer
public import Idempotent_Ultrafilters.LawRecurrence
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import all Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # A common reservoir for localized probability tests -/

@[expose] public section

namespace Idempotent_Ultrafilters

open Set Filter MeasureTheory
open Selective (Bits supp IsSelective)
open scoped Classical

variable {p : Ultrafilter ℕ}

/-- Analytic failure sets admit one reservoir below any prescribed large set. -/
theorem Selective.IsSelective.avoid_analytic (hp : IsSelective p)
    {Q : Set ℕ → Prop} (hq : AnalyticSet {x : Bits | ¬ Q (supp x)})
    (holds : ∀ X ∈ p, Q X) {A : Set ℕ} (ha : A ∈ p) :
    ∃ H ∈ p, H ⊆ A ∧ ∀ X ⊆ H, X.Infinite → Q X := by
  have code (X : Set ℕ) : ∃ x, supp x = X :=
    ⟨fun i => decide (i ∈ X), by ext i; simp [supp]⟩
  rw [AnalyticSet] at hq
  rcases hq with empty | ⟨f,hf,eq⟩
  · refine ⟨A,ha,Subset.rfl,fun X _ _ => ?_⟩
    obtain ⟨x,rfl⟩ := code X
    exact Classical.byContradiction fun hn =>
      notMem_empty x (empty ▸ (show x ∈ {x : Bits | ¬ Q (supp x)} from hn))
  let C := {z : Bits × (ℕ → ℕ) | z.1 = f z.2}
  have hc : IsClosed C := isClosed_eq continuous_fst (hf.comp continuous_snd)
  have bad (x y) (he : (x,y) ∈ C) : supp x ∉ p := by
    have hh : x ∈ range f := ⟨y,(show x = f y from he).symm⟩
    rw [eq] at hh
    exact fun hx => hh (holds _ hx)
  obtain ⟨D,hd,exclude⟩ := hp.transfer hc bad
  refine ⟨D ∩ A,inter_mem hd ha,inter_subset_right,fun X hs hi => ?_⟩
  obtain ⟨x,rfl⟩ := code X
  by_contra hn
  have hx : x ∈ range f := eq.symm ▸ (show x ∈ {x : Bits | ¬ Q (supp x)} from hn)
  obtain ⟨y,hy⟩ := hx
  exact hi (exclude x y hy.symm (hs.trans inter_subset_left))

namespace Law

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
  {P : E → ℕ → Set Ω}

/-- On each infinite subreservoir, almost every sample meets every finite
demand from the given countable set, arbitrarily far out. The exceptional
null set may depend on the subreservoir but not on the demand. -/
def Repeats (P : E → ℕ → Set Ω) (L : Set E) (X : Set ℕ) (x : Ω) :=
  ∀ F : Finset L, ∀ b : ℕ, ∃ n ∈ X, b < n ∧ ∀ i ∈ F, x ∈ P i.val n

theorem repeats_measurable (hm : ∀ e n, MeasurableSet (P e n))
    {L : Set E} (hl : L.Countable) :
    MeasurableSet {z : Bits × Ω | Repeats P L (supp z.1) z.2} := by
  let _ : Countable L := hl.to_subtype
  unfold Repeats
  simp only [ofPred_forall,ofPred_exists,ofPred_and]
  refine MeasurableSet.iInter fun F => MeasurableSet.iInter fun b =>
    MeasurableSet.iUnion fun n => ?_
  refine MeasurableSet.inter ?_ (MeasurableSet.inter (MeasurableSet.const _) ?_)
  · have m : Measurable (fun z : Bits × Ω => z.1 n) :=
      (measurable_pi_apply n).comp measurable_fst
    exact m (measurableSet_singleton true)
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (hm i.val n).preimage measurable_snd

theorem Recurs.thin (hr : Recurs μ (p : Filter ℕ) P) (hp : IsSelective p)
    (hm : ∀ e n, MeasurableSet (P e n)) {L : Set E} (hl : L.Countable)
    {A : Set ℕ} (ha : A ∈ p) :
    ∃ H ∈ p, H ⊆ A ∧ ∀ X ⊆ H, X.Infinite → ∀ᵐ x ∂μ.val, Repeats P L X x := by
  let _ : Countable L := hl.to_subtype
  have : IsProbabilityMeasure μ.val := μ.property
  let _ : MetricSpace Bits := TopologicalSpace.metrizableSpaceMetric _
  have : PolishSpace Bits := by constructor
  apply hp.avoid_analytic _ _ ha
  · have hm' : MeasurableSet {z : Bits | ∀ᵐ x ∂μ.val, Repeats P L (supp z) x} :=
      (measurable_measure_prodMk_left (ν := μ.val) (repeats_measurable hm hl).compl)
        (measurableSet_singleton 0)
    exact hm'.compl.analyticSet
  · intro X hx
    apply ae_all_iff.mpr
    intro F
    filter_upwards [hr X hx (F.image Subtype.val)] with x h
    intro b
    obtain ⟨n,hn,hb,e⟩ := h b
    exact ⟨n,hn,hb,fun i hi => e i.val (Finset.mem_image_of_mem _ hi)⟩

end Law

end Idempotent_Ultrafilters
