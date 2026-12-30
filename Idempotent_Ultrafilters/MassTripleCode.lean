module

public import Idempotent_Ultrafilters.MassTripleDigits

/-! # Coding the limiting joint law by a real of the outer universe -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Words Law Law.Orbit Filter
open scoped Topology Classical symmDiff

variable {N W : Set V} {v : Mixed.Family} {R X A : Set ℕ}
  (d : System N W v R) (c : Word ≃ ℕ) (s : ℕ → Member d.B)

set_option synthInstance.maxSize 512


open Idempotent_Ultrafilters.Universe.Dyadic

namespace System

variable (a : Mask)

noncomputable def binary (π : Joint Decorated Decorated) :=
  (π.map (tripleRead a)).map (tripleDigits c)

theorem slice_mass {g : V} (hg : g ∈ masks N) (k : ℕ) :
    let Y := d.slice s (if a = ∅ then ∅ else g) k
    Y ∈ d.stage.C ∧ weight (binary c a (d.translated c s g)) k = d.w Y := by
  let f := pairScan c.toEmbedding s (origin d.model) (d.pick g)
  have mf := pair_measurable c.toEmbedding s (origin d.model) (d.pick g)
  have cs : Continuous (scan c.toEmbedding s) :=
    ((continuous_pi fun _ => continuous_apply _).prodMk
      (continuous_pi fun _ => continuous_apply _)).prodMk
        (continuous_pi fun _ => continuous_apply _)
  have cf : Continuous f := (cs.comp (side_continuous _)).prodMk (cs.comp (side_continuous _))
  have ct := tripleRead_continuous a
  have cd := tripleDigits_continuous c
  have e := word_clopen k
  unfold binary translated
  rw [Cube.map_map _ cd.measurable ct.measurable,
    Cube.map_map _ (cd.measurable.comp ct.measurable) mf,weight,measureReal_def,
    ProbabilityMeasure.map_apply' _ ((cd.measurable.comp ct.measurable).comp mf).aemeasurable
      (Cube.measurable e)]
  apply d.fixed_mass _ (e.preimage ((cd.comp ct).comp cf))
  intro n
  ext x
  rw [slice,ZFSet.mem_sep,ZFSet.mem_sep]
  apply and_congr_right
  intro _
  have eq := d.tripleSegment_eq c s a (d.pick g) n x
  have ep : (d.pick g).val = g := by simp [pick,hg]
  dsimp only at eq
  rw [ep] at eq
  rw [← eq]
  rfl

variable {p : Ultrafilter V} {π : Joint Decorated Decorated}

theorem weight_tendsto (t : Tendsto (d.translated c s) p.toFilter (𝓝 π)) (k : ℕ) :
    Tendsto (fun g => weight (binary c a (d.translated c s g)) k) p.toFilter
      (𝓝 (weight (binary c a π) k)) := by
  have t₁ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ t
    (tripleRead_continuous a)
  have t₂ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ t₁
    (tripleDigits_continuous c)
  have e : (binary c a π).toMeasure (frontier {x | word k x}) = 0 := by
    rw [isClopen_iff_frontier_eq_empty.mp (word_clopen k),measure_empty]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' t₂ e)

/-- Only the trace on internal events is needed to code this particular limit.
There is no assumption that the external ultrafilter belongs to either model. -/
theorem triple_code (h : TransitiveZF W) (inc : N ⊆ W)
    (ms : omegaGraph (fun i => (s i).val) ∈ W)
    (tr : Trace W p.toFilter) (ev : ∀ᶠ g in p, g ∈ masks N)
    (t : Tendsto (d.translated c s) p.toFilter (𝓝 π)) :
    code (binary c a π) ∈ reals W := by
  obtain ⟨w,hw,eq⟩ := d.lift_price h inc
  apply code_of_comparisons h
  intro n k i j hk hi hj
  let f := fun v : Env n => fun g : V =>
    w (d.slice s (if a = ∅ then ∅ else g) (k v))
  have cut : Cut W (fun v : Env (n+1) => f (drop v) (v 0)) := by
    apply hw
    apply d.slice_term s h inc ms hk.lift
    by_cases e : a = ∅
    · simp only [e,ite_true]
      exact Term.param h.empty
    · simp only [ite_eq_right e]
      exact Universe.first W n
  have lim : Cut W (fun v => weight (binary c a π) (k v)) := by
    apply cut.limit tr h
    intro v _
    refine (d.weight_tendsto c s a t (k v)).congr' ?_
    filter_upwards [ev] with g hg
    obtain ⟨mem,mass⟩ := d.slice_mass c s a hg (k v)
    exact mass.trans (eq _ mem).symm
  exact lim.lower id hi hj

end System

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
