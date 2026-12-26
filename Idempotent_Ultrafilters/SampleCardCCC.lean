module

public import Idempotent_Ultrafilters.SampleMenuOptions
public import Idempotent_Ultrafilters.SampleGeneric
public import Idempotent_Ultrafilters.UniverseTrackDiagonal
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Internal countability from positive weights

Only a ground table of threshold comparisons is needed. The probability
space and its events may be external to the transitive model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName MeasureTheory Set Filter
open scoped ENNReal Topology

variable {B : Set V}

theorem FiniteV.small {x : V} (e : FiniteV x) (h : TransitiveZF B) (hx : x ∈ B) : SmallSet B x := by
  obtain ⟨_,f,mf,hf,cover⟩ := (finiteV_iff h hx).mp e
  refine ⟨f,mf,hf,fun z hz => ?_⟩
  obtain ⟨m,hm,eq⟩ := cover z hz
  obtain ⟨i,_,rfl⟩ := mem_nat_iff.mp hm
  exact ⟨i,eq⟩

namespace Site

variable {I : Type} [Preorder I]

/-- Internal countability follows from an internally coded covering by
levels in which arbitrary antichains are externally finite. -/
theorem ccc_of_levels (S : Site B I) (h : TransitiveZF B) (hc : InternalChoice B)
    {L : V} (ml : L ∈ B) (cover : ∀ p, ∃ n : ℕ, ZFSet.pair (S.code p) (nat n) ∈ L)
    (finite : ∀ n : ℕ, ∀ A : Set I, A.Pairwise (fun p q => ¬ Together p q) →
      (∀ p ∈ A, ZFSet.pair (S.code p) (nat n) ∈ L) → A.Finite) :
    ∀ A, S.MaximalFamily A → SmallSet B (S.labels A) := by
  intro A ha
  let s (n : ℕ) := ZFSet.sep (fun z => ZFSet.pair z (nat n) ∈ L) (S.labels A)
  have ms : omegaGraph s ∈ B := by
    apply omegaGraph_of_term h
    exact WellOrdering.restrictTerm h (S.labels_of_coded h ha.coded)
      (fun v : Env 1 => fun z => ZFSet.pair z (nat (num (v 0))) ∈ L)
      ((Term.param ml).relation (first B 1) ((first B 0).num h).lift h)
  have small (n) : SmallSet B (s n) := by
    apply FiniteV.small _ h ((Diagonal.term h ms (Term.param (n := 0)
      (nat_mem_model h n))).closed Fin.elim0 (fun i => Fin.elim0 i))
    have fin := finite n {p ∈ A | ZFSet.pair (S.code p) (nat n) ∈ L}
      (ha.apart.mono (fun _ hp => hp.1)) (fun _ hp => hp.2)
    apply (fin.image S.code).subset
    intro z hz
    obtain ⟨hz',lt⟩ := ZFSet.mem_sep.mp (show z ∈ s n from hz)
    obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp hz'
    exact ⟨p.val,⟨p.property,lt⟩,rfl⟩
  apply (SmallSet.union h (hc.dependentChoice h) ms small).subset
  intro x hx
  obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp hx
  obtain ⟨n,en⟩ := cover p.val
  exact ZFSet.mem_sUnion.mpr ⟨_,ZFSet.mem_range.mpr ⟨n,rfl⟩,
    ZFSet.mem_sep.mpr ⟨S.code_mem_labels p.property,en⟩⟩

namespace FullWeights

variable {S : Site B I} {Λ : Type*} [MeasurableSpace Λ] {ν : Measure Λ}
  [IsProbabilityMeasure ν] {E : I → Set Λ}

/-- The threshold levels need not be exact: each coded level attests
a positive lower bound, and together they must cover all conditions. -/
theorem ccc_of_cover (w : S.FullWeights ν E) (h : TransitiveZF B) (hc : InternalChoice B)
    {L : V} (ml : L ∈ B) (cover : ∀ p, ∃ n : ℕ, ZFSet.pair (S.code p) (nat n) ∈ L)
    (bound : ∀ n : ℕ, ∃ ε : ℝ≥0∞, 0 < ε ∧
      ∀ p, ZFSet.pair (S.code p) (nat n) ∈ L → ε ≤ ν (E p)) :
    ∀ A, S.MaximalFamily A → SmallSet B (S.labels A) := by
  apply S.ccc_of_levels h hc ml cover
  intro n A apart level
  obtain ⟨ε,he,pos⟩ := bound n
  have fin := Measure.finite_const_le_meas_of_disjoint_iUnion₀ ν he
    (As := fun p : A => E p.val) (fun p => w.measurable p.val)
    (fun p q ne => w.disjoint _ _ (apart p.property q.property
      (fun e => ne (Subtype.ext e)))) (measure_ne_top _ _)
  apply (fin.image (fun p : A => p.val)).subset
  exact fun p hp => ⟨⟨p,hp⟩,pos p (level p hp),rfl⟩

theorem ccc (w : S.FullWeights ν E) (h : TransitiveZF B) (hc : InternalChoice B)
    (pos : ∀ p, 0 < ν (E p)) {L : V} (ml : L ∈ B)
    (test : ∀ p n, ZFSet.pair (S.code p) (nat n) ∈ L ↔ 1 / 2 ^ (n+1) < ν (E p)) :
    ∀ A, S.MaximalFamily A → SmallSet B (S.labels A) := by
  apply w.ccc_of_cover h hc ml
  · have lim : Tendsto (fun n : ℕ => (1 : ℝ≥0∞) / 2 ^ (n+1)) atTop (𝓝 0) := by
      simp only [one_div,ENNReal.inv_pow]
      exact (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.one_half_lt_one).comp
        (tendsto_add_atTop_nat 1)
    intro p
    obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds (pos p))).exists
    exact ⟨n,(test p n).mpr hn⟩
  · intro n
    refine ⟨1 / 2 ^ (n+1),?_,fun p e => ((test p n).mp e).le⟩
    rw [one_div,ENNReal.inv_pos]
    exact ENNReal.pow_ne_top (by norm_num)

end FullWeights

end Site

end Idempotent_Ultrafilters.Universe
