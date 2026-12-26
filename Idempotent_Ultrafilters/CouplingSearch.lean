module

public import Idempotent_Ultrafilters.TableCoupling
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Analytic parameter sets for couplings with a Borel support constraint -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law

open Set MeasureTheory ProbabilityTheory TopologicalSpace Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Evaluation on a Borel set is Borel for the weak topology. -/
theorem measurable_weak (S : Set X) (hs : MeasurableSet S) :
    @Measurable _ _ (borel (ProbabilityMeasure X)) _
      (fun π : ProbabilityMeasure X => (π : Measure X) S) := by
  let _ : MeasurableSpace (ProbabilityMeasure X) := borel _
  have : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
  have hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom {s : Set X | IsOpen s} :=
    BorelSpace.measurable_eq
  induction S, hs using MeasurableSpace.induction_on_inter hgen isPiSystem_isOpen with
  | empty => simp
  | basic s hs =>
    apply LowerSemicontinuous.measurable
    exact lowerSemicontinuous_iff_le_liminf.mpr fun π =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto
        (show Tendsto id (𝓝 π) (𝓝 π) from tendsto_id) hs
  | compl s hs ih =>
    simp_rw [measure_compl hs (measure_ne_top _ _),measure_univ]
    exact measurable_const.sub ih
  | iUnion f hd hf ih =>
    simp_rw [measure_iUnion hd hf]
    exact Measurable.tsum ih

variable {B : Type} [TopologicalSpace B] [PolishSpace B] [MeasurableSpace B] [BorelSpace B]

theorem analytic_constraint [CompactSpace X]
    {C : Set (ProbabilityMeasure X)} (hc : IsClosed C)
    {E : B → X → Prop} (he : MeasurableSet {z : B × X | E z.1 z.2}) :
    AnalyticSet {b | ∃ π ∈ C, ∀ᵐ x ∂(π : Measure X), E b x} := by
  let _ : MeasurableSpace (ProbabilityMeasure X) := borel _
  have : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
  let _ : MetricSpace (ProbabilityMeasure X) := metrizableSpaceMetric _
  let K : Kernel (B × ProbabilityMeasure X) X :=
    ⟨fun z => z.2.val, Measure.measurable_of_measurable_coe _
      fun S hS => (measurable_weak S hS).comp measurable_snd⟩
  have : IsMarkovKernel K := ⟨fun z => z.2.property⟩
  have hm : MeasurableSet {z : B × ProbabilityMeasure X |
      ∀ᵐ x ∂(z.2 : Measure X), E z.1 x} := by
    have hp : MeasurableSet {w : (B × ProbabilityMeasure X) × X | ¬ E w.1.1 w.2} :=
      he.compl.preimage (measurable_fst.fst.prodMk measurable_snd)
    exact (Kernel.measurable_kernel_prodMk_left (κ := K) hp) (measurableSet_singleton 0)
  let S := {z : B × ProbabilityMeasure X | z.2 ∈ C ∧ ∀ᵐ x ∂(z.2 : Measure X), E z.1 x}
  have hS : MeasurableSet S := (hc.measurableSet.preimage measurable_snd).inter hm
  have h : {b | ∃ π ∈ C, ∀ᵐ x ∂(π : Measure X), E b x} = Prod.fst '' S := by
    ext b
    constructor
    · rintro ⟨π,hπ,he⟩
      exact ⟨(b,π),⟨hπ,he⟩,rfl⟩
    · rintro ⟨⟨a,π⟩,⟨hπ,he⟩,rfl⟩
      exact ⟨π,hπ,he⟩
  rw [h]
  exact hS.analyticSet.image_of_continuous continuous_fst

theorem analytic_coupled [CompactSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {E : B → X → X → Prop}
    (he : MeasurableSet {z : B × X × X | E z.1 z.2.1 z.2.2}) :
    AnalyticSet {b | Coupled ν (E b)} := by
  let v : ProbabilityMeasure X := ⟨ν,inferInstance⟩
  let C := {π : ProbabilityMeasure (X × X) | π.map Prod.fst = v ∧ π.map Prod.snd = v}
  have hc : IsClosed C := (isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst)
    continuous_const).inter (isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd)
    continuous_const)
  have e : {b | Coupled ν (E b)} =
      {b | ∃ π ∈ C, ∀ᵐ x ∂(π : Measure (X × X)), E b x.1 x.2} := by
    ext b
    constructor
    · rintro ⟨π,hπ,h₁,h₂,h⟩
      exact ⟨⟨π,hπ⟩,⟨Subtype.ext h₁,Subtype.ext h₂⟩,h⟩
    · rintro ⟨π,⟨h₁,h₂⟩,h⟩
      exact ⟨π.val,π.property,congrArg Subtype.val h₁,congrArg Subtype.val h₂,h⟩
  rw [e]
  exact analytic_constraint (E := fun b x => E b x.1 x.2) hc he

open Words
open scoped symmDiff Classical

abbrev Query := (Word → Bool) × (ℕ → Bool)

def Solvable (F : Tests) (ν : Measure Sample) (b : Query) :=
  Coupled ν (Paired F (support b.1) (support b.2))

theorem analytic_solvable {F : Tests} (hm : ∀ i n, Measurable (fun s => F i s n))
    (ν : Measure Sample) [IsProbabilityMeasure ν] :
    AnalyticSet {b | Solvable F ν b} := by
  let _ : MetricSpace Query := metrizableSpaceMetric Query
  apply analytic_coupled (E := fun b : Query => Paired F (support b.1) (support b.2)) ν
  let g (z : Query × Sample × Sample) := fun i => z.2.1.1 i ^^ z.2.2.1 i
  have e (z : Query × Sample × Sample) :
      support z.1.1 = support z.2.1.1 ∆ support z.2.2.1 ↔ g z = z.1.1 := by
    have hs : support (g z) = support z.2.1.1 ∆ support z.2.2.1 :=
      support_pairBits (m := Prod.fst) z.2.1 z.2.2 z.1.2
    rw [← hs]
    exact ⟨fun h => by rw [← bits_support (g z),← h,bits_support], fun h => by rw [h]⟩
  simp only [Paired,e]
  have hmasks : MeasurableSet {z : Query × Sample × Sample | g z = z.1.1} := by
    simp only [funext_iff]
    apply measurableSet_setOfPred.mpr
    refine Measurable.forall fun i => Measurable.eq ?_ ((measurable_pi_apply i).comp measurable_fst.fst)
    have hh : Measurable (fun z : Query × Sample × Sample => (z.2.1.1 i, z.2.2.1 i)) :=
      ((measurable_pi_apply i).comp measurable_snd.fst.fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd.snd.fst)
    exact (measurable_of_countable (f := fun p : Bool × Bool => p.1 ^^ p.2)).comp hh
  refine hmasks.inter (s₂ := {z : Query × Sample × Sample |
    JointFinite F (support z.1.2) z.2.1 z.2.2}) ?_
  have he (i m : ℕ) : Measurable (fun s : Sample => F i s m = s.2 i) :=
    (hm i m).eq ((measurable_pi_apply i).comp measurable_snd)
  have inf (S : Set ℕ) : S.Infinite ↔ ∀ k, ∃ n ∈ S, k < n := by
    refine ⟨fun hi => hi.exists_gt,fun h hf => ?_⟩
    obtain ⟨k,hk⟩ := hf.bddAbove
    obtain ⟨n,hn,hl⟩ := h k
    exact hl.not_ge (hk hn)
  simp only [JointFinite,inf,mem_ofPred_eq,support]
  apply measurableSet_setOfPred.mpr
  exact Measurable.forall fun L => Measurable.forall fun k => Measurable.exists fun n =>
    (((((measurable_pi_apply n).comp measurable_fst.snd).eq measurable_const).and
      (Measurable.forall fun i => measurable_const.imp
        (((he i n).comp measurable_snd.fst).and ((he i n).comp measurable_snd.snd)))).and
      measurable_const)

end Idempotent_Ultrafilters.Law
