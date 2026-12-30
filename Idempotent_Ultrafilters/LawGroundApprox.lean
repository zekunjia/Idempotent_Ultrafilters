module

public import Idempotent_Ultrafilters.LawGroundApproxLaw

/-! # Simultaneous ground-model clopens, valid in every listing -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512


open LiteralCharge

variable (d : System N W v R) {C : Listing} {f : ℕ → Position N}

theorem projected (hm : N.Countable) (hv : univ ∈ v)
    (f : ℕ → Position N) {U : Set Law.Sample} (u : MeasurableSet U) :
    (d.law.map (sampler d f)).toMeasure.real U =
      (LiteralCharge.law d).toMeasure.real (observe d f ⁻¹' U) := by
  rw [sampler,← marginal d f hm hv,measureReal_def,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (observe_measurable d f) u,measureReal_def]

theorem all_presentations (hm : N.Countable) (hv : univ ∈ v)
    (q : Position N) (m k : ℕ) :
    let t := result d (address q) m k
    t ∈ tables N ∧ FiniteV (leftPart t) ∧ IsClopen (table t) ∧
    ∀ (C : Listing) (f : ℕ → Position N), (∀ n, C.term n = (f n).term) →
      ∀ i, C.term i = q.term →
        IsClopen (localBits C i ⁻¹' table t) ∧
        (LiteralCharge.law d).toMeasure.real (observe d f ⁻¹' discrepancy C i m t) < (1/2 : ℝ) ^ k ∧
        (d.law.map (sampler d f)).toMeasure.real (discrepancy C i m t) < (1/2 : ℝ) ^ k := by
  obtain ⟨L,g,l,e⟩ := rooted q
  obtain ⟨mt,ft,err⟩ := bounds d l 0 m k
  rw [projected d hm hv g (discrepancy_measurable _ _ _ ft)] at err
  rw [e] at mt ft err
  intro t
  refine ⟨mt,ft,clopen ft,fun C f a i h => ⟨(clopen ft).preimage (local_continuous C i),?_⟩⟩
  have eq := discrepancy_eq d a l.eq (h.trans (by rw [l.eq,e] : q.term = L.term 0)) m t
  rw [projected d hm hv f (discrepancy_measurable _ _ _ ft),eq]
  exact ⟨err,err⟩

/-- A single functional graph is chosen in the smaller model before
any external list of terms. Each query returns a finite truth table.
The bound holds both on the joint ground law and on the projected law,
also for repeated terms and different presentations of the same tree. -/
theorem simultaneous (hm : N.Countable) (hv : univ ∈ v) :
    ∃ G ∈ N, Functional G ∧
    ∀ (q : Position N) (m k : ℕ), ∃ t,
      ZFSet.pair (keyAt (address q) m k) t ∈ G ∧
      t ∈ tables N ∧ FiniteV (leftPart t) ∧ IsClopen (table t) ∧
      ∀ (C : Listing) (f : ℕ → Position N), (∀ n, C.term n = (f n).term) →
        ∀ i, C.term i = q.term →
          IsClopen (localBits C i ⁻¹' table t) ∧
          (LiteralCharge.law d).toMeasure.real (observe d f ⁻¹' discrepancy C i m t) <
            (1/2 : ℝ) ^ k ∧
          (d.law.map (sampler d f)).toMeasure.real (discrepancy C i m t) < (1/2 : ℝ) ^ k := by
  obtain ⟨G,mG,a,b⟩ := specification d
  exact ⟨G,mG,a,fun q m k => ⟨_,b q m k,all_presentations d hm hv q m k⟩⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass
