module

public import Idempotent_Ultrafilters.LawWindow

/-! # Lifting simultaneous test equations to closed coordinates

We adjoin one bit per equation at each possible index. With fixed marginals
weak limits on the enlarged space are supported on the intended graphs, even
when the original equations are only Borel.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Law.Orbit

open Set MeasureTheory Words Filter
open scoped Classical symmDiff

abbrev Decorated := Sample × (ℕ × ℕ → Bool)

def decorate (T : Tests) (s : Sample) : Decorated := (s,fun a => T a.1 s a.2)

def liftPair (T : Tests) (z : Sample × Sample) : Decorated × Decorated :=
  (decorate T z.1,decorate T z.2)

def forget (z : Decorated × Decorated) : Sample × Sample := (z.1.1,z.2.1)

variable {T : Tests} (ht : ∀ i n, Measurable (fun s => T i s n))

include ht in
theorem measurable_decorate : Measurable (decorate T) :=
  measurable_id.prodMk (measurable_pi_iff.mpr fun a => ht a.1 a.2)

include ht in
theorem measurable_liftPair : Measurable (liftPair T) :=
  ((measurable_decorate ht).comp measurable_fst).prodMk
    ((measurable_decorate ht).comp measurable_snd)

theorem measurable_forget : Measurable forget := measurable_fst.fst.prodMk measurable_snd.fst

def demand (X : Set ℕ) (k b : ℕ) : Set (Decorated × Decorated) :=
  {z | ∃ m ≤ b, k ≤ m ∧ m ∈ X ∧ ∀ i < k,
    z.1.2 (i,m) = z.1.1.2 i ∧ z.2.2 (i,m) = z.2.1.2 i}

theorem closed_demand (X : Set ℕ) (k b : ℕ) : IsClosed (demand X k b) := by
  have e : demand X k b =
      ⋃ m ∈ Iic b, {z : Decorated × Decorated | k ≤ m ∧ m ∈ X ∧ ∀ i < k,
        z.1.2 (i,m) = z.1.1.2 i ∧ z.2.2 (i,m) = z.2.1.2 i} := by
    ext z
    simp only [demand,mem_iUnion,exists_prop,mem_Iic,mem_ofPred_eq]
  rw [e]
  refine (finite_Iic b).isClosed_biUnion fun m _ => ?_
  simp only [ofPred_and,ofPred_forall]
  refine isClosed_const.inter (isClosed_const.inter (isClosed_iInter fun i =>
    isClosed_iInter fun _ => IsClosed.inter ?_ ?_))
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_eq (by fun_prop) (by fun_prop)

def atMask (A : Mask) (i : Word) : Set (Decorated × Decorated) :=
  {z | (z.1.1.1 i ^^ z.2.1.1 i) = bits A i}

theorem closed_atMask (A : Mask) (i : Word) : IsClosed (atMask A i) := by
  have hm : Continuous (fun z : Decorated × Decorated => (z.1.1.1 i,z.2.1.1 i)) := by fun_prop
  exact isClosed_eq
    ((continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 ^^ p.2)).comp hm)
    continuous_const

theorem atMask_iff (A : Mask) (i : Word) (z : Decorated × Decorated) :
    z ∈ atMask A i ↔ (i ∈ support z.1.1.1 ∆ support z.2.1.1 ↔ i ∈ A) := by
  simp only [atMask,mem_ofPred_eq,mem_symmDiff,support]
  rw [Bool.eq_iff_iff,bits_true]
  cases z.1.1.1 i <;> cases z.2.1.1 i <;> simp

variable {ν : ProbabilityMeasure Sample} {π : Joint Decorated Decorated}

include ht in
theorem calibrated {f : Decorated × Decorated → Decorated}
    (hf : Measurable f) (he : π.map f = ν.map (decorate T)) :
    ∀ᵐ z ∂π.toMeasure, decorate T (f z).1 = f z := by
  have hm : MeasurableSet {x : Decorated | decorate T x.1 = x} :=
    measurableSet_eq_fun ((measurable_decorate ht).comp measurable_fst) measurable_id
  have h : ∀ᵐ x ∂(ν.map (decorate T)).toMeasure, decorate T x.1 = x := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff (measurable_decorate ht).aemeasurable hm).mpr
      (Eventually.of_forall fun _ => rfl)
  rw [← he,ProbabilityMeasure.toMeasure_map] at h
  exact ae_of_ae_map hf.aemeasurable h

include ht in
theorem project_joint (hl : π.map Prod.fst = ν.map (decorate T))
    (hr : π.map Prod.snd = ν.map (decorate T)) :
    let κ := π.map forget
    κ.val.map Prod.fst = ν.val ∧ κ.val.map Prod.snd = ν.val ∧
      κ.val.map (liftPair T) = π.val := by
  intro κ
  refine ⟨?_,?_,?_⟩
  · change (π.toMeasure.map forget).map Prod.fst = ν.toMeasure
    rw [Measure.map_map measurable_fst measurable_forget]
    change π.toMeasure.map (Prod.fst ∘ Prod.fst) = ν.toMeasure
    rw [← Measure.map_map measurable_fst measurable_fst,
      (show π.toMeasure.map Prod.fst = ν.toMeasure.map (decorate T) from
        congrArg ProbabilityMeasure.toMeasure hl),
      Measure.map_map measurable_fst (measurable_decorate ht)]
    exact Measure.map_id
  · change (π.toMeasure.map forget).map Prod.snd = ν.toMeasure
    rw [Measure.map_map measurable_snd measurable_forget]
    change π.toMeasure.map (Prod.fst ∘ Prod.snd) = ν.toMeasure
    rw [← Measure.map_map measurable_fst measurable_snd,
      (show π.toMeasure.map Prod.snd = ν.toMeasure.map (decorate T) from
        congrArg ProbabilityMeasure.toMeasure hr),
      Measure.map_map measurable_fst (measurable_decorate ht)]
    exact Measure.map_id
  · change (π.toMeasure.map forget).map (liftPair T) = π.toMeasure
    rw [Measure.map_map (measurable_liftPair ht) measurable_forget]
    have eq : liftPair T ∘ forget =ᵐ[π.toMeasure] id := by
      filter_upwards [calibrated ht measurable_fst hl,calibrated ht measurable_snd hr]
        with z hz₁ hz₂
      exact Prod.ext hz₁ hz₂
    rw [Measure.map_congr eq,Measure.map_id]

end Idempotent_Ultrafilters.Law.Orbit
