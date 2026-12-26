module

public import Idempotent_Ultrafilters.LawExtraReservoir
public import Idempotent_Ultrafilters.ArrayGeneric

/-! # Simultaneity for all external enumerations of countable ground data -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law.Orbit

open Set Words Universe MeasureTheory Filter
open Selective (IsSelective)
open scoped Classical

/-- The model bounds only the codes. The reservoir, the laws, the listings
and the subreservoirs are interpreted in the ambient universe. -/
theorem countable_model {p : Ultrafilter ℕ} (hp : IsSelective p) :
    ∃ μ : ProbabilityMeasure TablePoint, Cube.marginal μ Sum.inl = fair ∧
      (∀ a, μ.map (tableAction a) = μ) ∧
      ∀ B : Set V, B.Countable → ∀ t : V → Term, ∀ D ∈ p,
        ∃ H ∈ p, H ⊆ D ∧ ∀ C : Listing, range C.term ⊆ t '' B →
          ∀ A ∈ reals B, let π := μ.map (observe C (Arrays.mask A))
            Coupling C (μ.val.map C.observe) (Arrays.mask A) π ∧
            ∀ X ⊆ H, X.Infinite → Meets C (Arrays.mask A) π X := by
  obtain ⟨μ,hμ,hi,m,r⟩ := simultaneous_law hp
  refine ⟨μ,hμ,hi,fun B hb t D hd => ?_⟩
  have cr : (reals B).Countable := hb.preimage real_inj
  obtain ⟨H,hH,hs,u⟩ := r _ (hb.image t) _ (cr.image Arrays.mask) D hd
  exact ⟨H,hH,hs,fun C hc A ha =>
    ⟨(m C (Arrays.mask A)).1,u C hc _ (mem_image_of_mem Arrays.mask ha)⟩⟩

/-- Every code for a mask in the model works on every infinite subset of
one ambient reservoir. A short order suffices to start below any infinite
set; only the existence of a selective ultrafilter on that set is used. -/
theorem countable_readings {r : Bases.OrderRel} (ho : Bases.Short r)
    {D : Set ℕ} (hd : D.Infinite) :
    ∃ μ : ProbabilityMeasure TablePoint, Cube.marginal μ Sum.inl = fair ∧
      (∀ a, μ.map (tableAction a) = μ) ∧
      ∀ B : Set V, B.Countable → ∀ t : V → Term,
        ∃ H ⊆ D, H.Infinite ∧ ∀ C : Listing, range C.term ⊆ t '' B →
          let ν := μ.val.map C.observe
          (∀ᵐ s ∂ν, ∃ Y ⊆ H, Realizes C.tests s Y) ∧
          ∀ K : Set Sample, MeasurableSet K → 1 / 2 < ν.real K →
            ∀ A ∈ reals B, ∀ X ⊆ H, X.Infinite →
              ∃ s ∈ K, ∃ t ∈ K,
                PairedWitness Prod.fst (Realizes C.tests) (Arrays.mask A) X s t := by
  obtain ⟨p,hp,hD,_⟩ := Selective.meet_dense ho (fun _ => univ)
    (fun _ X hx => ⟨X,trivial,hx,Subset.rfl⟩) D hd
  obtain ⟨μ,hμ,hi,g⟩ := countable_model hp
  refine ⟨μ,hμ,hi,fun B hb t => ?_⟩
  obtain ⟨H,hH,hs,u⟩ := g _ (hb.insert (real ∅)) t D hD
  have inf := Forcing.infinite_mem hp.1 hH
  refine ⟨H,hs,inf,fun C hc => ?_⟩
  have : IsProbabilityMeasure (μ.val.map C.observe) := (μ.map C.observe).property
  let _ : MetricSpace Sample := TopologicalSpace.metrizableSpaceMetric Sample
  have e := u C (hc.trans (image_mono (subset_insert _ _)))
  have m := e ∅ (mem_insert _ _)
  have h0 := m.1.coupled (m.2 H Subset.rfl inf)
  refine ⟨?_,fun K hK hmass A ha X hx xi => ?_⟩
  · filter_upwards [(coupled_joint _ H h0).ae_witness] with s he
    obtain ⟨_,_,Y,hy,_,hy',_⟩ := he
    exact ⟨Y,hy,hy'⟩
  · have m' := e A (mem_insert_of_mem _ ha)
    have he := m'.1.coupled (m'.2 X hx xi)
    exact (coupled_joint _ _ he).same_set hK hmass

end Idempotent_Ultrafilters.Law.Orbit
