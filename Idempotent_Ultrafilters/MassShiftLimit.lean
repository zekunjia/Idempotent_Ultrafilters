module

public import Idempotent_Ultrafilters.MassShiftTrace
public import Idempotent_Ultrafilters.LawSymmetricLimit
public import Idempotent_Ultrafilters.MassBoardAction

/-! # A symmetric limit along the traceable filter on translations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Words Law Law.Orbit Filter
open scoped Topology Classical symmDiff

variable {N W : Set V} {v : Mixed.Family} {R X A : Set ℕ}
  (d : System N W v R) (c : Word ≃ ℕ) (s : ℕ → Member d.B)

set_option synthInstance.maxSize 512


namespace System

noncomputable def pick (g : V) : Member (masks N) :=
  if e : g ∈ masks N then ⟨g,e⟩ else origin d.model

noncomputable def translated (g : V) :=
  d.table.map (pairScan c.toEmbedding s (origin d.model) (d.pick g))

theorem swap_translated (g : V) : (d.translated c s g).map Prod.swap = d.translated c s g := by
  let a := d.pick g
  let f := pairScan c.toEmbedding s (origin d.model) a
  have m := pair_measurable c.toEmbedding s (origin d.model) a
  have mm : Measurable (move (B := d.B) d.model a) := Measurable.of_eval fun _ =>
    measurable_pi_apply _
  have e : Prod.swap ∘ f = f ∘ move d.model a := by
    have l : (⟨∅ ∆ a.val,mask_xor d.model (empty_mask d.model) a.property⟩ :
        Member (masks N)) = a := Subtype.ext ((symm_comm _ _).trans (symm_empty _))
    have r : (⟨a.val ∆ a.val,mask_xor d.model a.property a.property⟩ :
        Member (masks N)) = origin d.model := Subtype.ext (symm_self _)
    funext b
    change (scan c.toEmbedding s (side a b),scan c.toEmbedding s (side (origin d.model) b)) =
      (scan c.toEmbedding s (side ⟨∅ ∆ a.val,mask_xor d.model (empty_mask d.model) a.property⟩ b),
        scan c.toEmbedding s (side ⟨a.val ∆ a.val,mask_xor d.model a.property a.property⟩ b))
    rw [l,r]
  change (d.table.map f).map Prod.swap = _
  rw [Cube.map_map _ measurable_swap m,e,← Cube.map_map _ m mm,d.stationary]
  rfl

open Demand Sample.MenuTable

theorem translated_fits {P : V} {u : ℕ → ℕ} (b : Book N d.H d.B d.w P)
    {g : V} (hg : g ∈ masks N) {l : ℕ}
    (ok : FitsAt P X (mark (fun i => (s i).val) A) u l g) :
    let π := d.translated c s g
    π.map Prod.fst = d.law.map (scan c.toEmbedding s) ∧
    π.map Prod.snd = d.law.map (scan c.toEmbedding s) ∧
    (∀ i, c i < l → ∀ᵐ z ∂π.toMeasure, z ∈ atMask (c ⁻¹' A) i) ∧
    ∀ k < l, 1 - 1 / ((k : ℝ) + 1) ≤ π.toMeasure.real (demand X k (u k)) := by
  obtain ⟨J,rfl⟩ := subset_omega_iff.mp (mem_masks.mp hg).2
  have mj : J ∈ reals N := (mem_masks.mp hg).1
  have eq : d.pick (real J) = shift mj := dite_eq_left hg
  unfold translated
  rw [eq]
  apply d.reads.fixed_pair d.model d.universe_mem d.labels_mem d.sub d.charge d.valid
    (s := s) (c := c.toEmbedding) (A := A) (u := u) (X := X) (l := l) mj
  refine ⟨fun i hi => ?_,fun k hk => ?_⟩
  · by_cases m : i ∈ A <;> simpa [mark,rightPart_pair,nat_inj.eq_iff,m] using ok.1 i hi
  obtain ⟨a,ha,kb,nb,p,x⟩ := ok.2 k hk
  obtain ⟨q,z⟩ := b.sound a ha
  refine ⟨tests (leftPart a),base (leftPart a),q.2.1,q.2.2.1,?_,x,?_⟩
  · simpa only [Covers,mark,leftPart_pair] using p
  simpa only [Paid,window,kb,nb] using z

theorem translated_limit {P : V} {u : ℕ → ℕ} (b : Book N d.H d.B d.w P)
    {p : Ultrafilter V} (ev : ∀ᶠ g in p, g ∈ masks N)
    (ok : ∀ l, ∀ᶠ g in p, FitsAt P X (mark (fun i => (s i).val) A) u l g) :
    ∃ π, Tendsto (d.translated c s) p.toFilter (𝓝 π) ∧
      Fulfilled (d.law.map (scan c.toEmbedding s)) (c ⁻¹' A) X u π ∧ π.map Prod.swap = π := by
  let f := d.translated c s
  obtain ⟨π,_,t⟩ := isCompact_univ.ultrafilter_le_nhds' (p.map f) univ_mem
  have ht : Tendsto f p.toFilter (𝓝 π) := t
  refine ⟨π,ht,Fulfilled.limit ht ?_ ?_ ?_ ?_,?_⟩
  · filter_upwards [ev,ok 0] with g hg fg
    exact (d.translated_fits c s b hg fg).1
  · filter_upwards [ev,ok 0] with g hg fg
    exact (d.translated_fits c s b hg fg).2.1
  · intro i
    filter_upwards [ev,ok (c i + 1)] with g hg fg
    exact (d.translated_fits c s b hg fg).2.2.1 i (Nat.lt_succ_self _)
  · intro k
    filter_upwards [ev,ok (k+1)] with g hg fg
    exact (d.translated_fits c s b hg fg).2.2.2 k (Nat.lt_succ_self _)
  · exact tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous f π ht continuous_swap)
      (ht.congr' (.of_forall fun g => (d.swap_translated c s g).symm))

end System

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
