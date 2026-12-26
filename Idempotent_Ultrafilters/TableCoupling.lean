module

public import Idempotent_Ultrafilters.Separation
public import Idempotent_Ultrafilters.LawRecurrence

/-! # From invariant tables to simultaneous realizations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law

open Filter Set Words MeasureTheory
open scoped symmDiff Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def draw (f : Ω → Sample) (T : Ω → Ω) := fun x => (f x, f (T x))

theorem invariant_coupling {ν : Measure Sample} {T : Ω → Ω} {f : Ω → Sample}
    (hm : Measurable f) (hf : μ.map f = ν)
    (ht : Measurable T) (hi : μ.map T = μ) (he : ∀ x, T (T x) = x)
    {r : Sample → Sample → Prop} (hr : MeasurableSet {z : Sample × Sample | r z.1 z.2})
    (h : ∀ᵐ x ∂μ, r (f x) (f (T x))) :
    ∃ π : Measure (Sample × Sample), IsProbabilityMeasure π ∧
      π.map Prod.fst = ν ∧ π.map Prod.snd = ν ∧ π.map Prod.swap = π ∧
      ∀ᵐ z ∂π, r z.1 z.2 := by
  have hg : Measurable (draw f T) := hm.prodMk (hm.comp ht)
  let π := μ.map (draw f T)
  have hπ : IsProbabilityMeasure π := ⟨by
    unfold π
    rw [Measure.map_apply hg MeasurableSet.univ]
    simp⟩
  refine ⟨π,hπ,?_,?_,?_,?_⟩
  · unfold π
    rw [Measure.map_map measurable_fst hg]
    exact hf
  · unfold π
    rw [Measure.map_map measurable_snd hg]
    change μ.map (f ∘ T) = ν
    rw [← Measure.map_map hm ht,hi,hf]
  · have e : Prod.swap ∘ draw f T = draw f T ∘ T := by
      funext x
      simp [draw,he]
    unfold π
    rw [Measure.map_map measurable_swap hg,e,← Measure.map_map hg ht,hi]
  · exact (ae_map_iff hg.aemeasurable hr).mpr h

theorem paired_measurable {F : Tests} (hm : ∀ i m, Measurable (fun s => F i s m))
    (A : Mask) (X : Set ℕ) : MeasurableSet {z : Sample × Sample | Paired F A X z.1 z.2} := by
  let g : Sample × Sample → Word → Bool := fun z i => z.1.1 i ^^ z.2.1 i
  have hg : Continuous g := by
    refine continuous_pi fun i => ?_
    have h : Continuous (fun z : Sample × Sample => (z.1.1 i, z.2.1 i)) := by fun_prop
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 ^^ p.2)).comp h
  have e (z : Sample × Sample) :
      A = support z.1.1 ∆ support z.2.1 ↔ g z = bits A := by
    have hs : support (g z) = support z.1.1 ∆ support z.2.1 :=
      support_pairBits (m := Prod.fst) z.1 z.2 z.1.2
    rw [← hs]
    exact ⟨fun h => by rw [h,bits_support], fun h => by rw [h,support_bits]⟩
  simp only [Paired,e]
  exact ((isClosed_singleton.preimage hg).measurableSet).inter (measurable_joint hm X)

theorem table_pair {ν : Measure Sample} {T : Ω → Ω} {f : Ω → Sample}
    {A : Mask} {F : Tests} {X : Set ℕ}
    (hm : Measurable f) (hf : μ.map f = ν)
    (ht : Measurable T) (hi : μ.map T = μ) (he : ∀ x, T (T x) = x)
    (hb : ∀ i n, Measurable (fun s => F i s n))
    (ha : ∀ x, A = support (f x).1 ∆ support (f (T x)).1)
    (hr : ∀ L : Finset ℕ, ∀ᵐ x ∂μ, ∀ b : ℕ, ∃ n ∈ X, b < n ∧
      ∀ i ∈ L, F i (f x) n = (f x).2 i ∧ F i (f (T x)) n = (f (T x)).2 i) :
    Coupled ν (Paired F A X) := by
  have h : ∀ᵐ x ∂μ, Paired F A X (f x) (f (T x)) := by
    filter_upwards [ae_all_iff.mpr hr] with x hx
    refine ⟨ha x,fun L hL => ?_⟩
    obtain ⟨k,hk⟩ := hL.bddAbove
    obtain ⟨n,hn,hb,hi⟩ := hx L k
    exact hb.not_ge (hk (show n ∈ _ from ⟨hn,hi⟩))
  obtain ⟨π,hπ,h₁,h₂,_,hπr⟩ :=
    invariant_coupling hm hf ht hi he (paired_measurable hb A X) h
  exact ⟨π,hπ,h₁,h₂,hπr⟩

end Idempotent_Ultrafilters.Law
