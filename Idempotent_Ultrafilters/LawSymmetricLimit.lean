module

public import Idempotent_Ultrafilters.LawExtraSymmetry
public import Idempotent_Ultrafilters.LawWindowLimit

/-! # Canonical projection of an exchangeable decorated coupling -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law.Orbit

open MeasureTheory Set Filter Words
open scoped Classical

noncomputable def tripleRead (A : Mask) : Decorated × Decorated → Triple := assemble A ∘ forget

theorem tripleRead_continuous (A : Mask) : Continuous (tripleRead A) := by
  unfold tripleRead assemble forget
  by_cases e : A = ∅ <;> simp only [e,ite_true,ite_false,Function.comp_def] <;> fun_prop

theorem Fulfilled.symmetric {T : Listing} {ν : ProbabilityMeasure Sample}
    {A : Mask} {X : Set ℕ} {u : ℕ → ℕ} {π : Joint Decorated Decorated}
    (f : Fulfilled (ν.map (decorate T.tests)) A X u π)
    (hc : ∀ᵐ z ∂ν.toMeasure, Consistent T z.2)
    (swap : π.map Prod.swap = π) :
    Coupling T ν.toMeasure A (π.map (tripleRead A)) ∧ Meets T A (π.map (tripleRead A)) X := by
  obtain ⟨l,r,e⟩ := f.project T.measurable_tests
  obtain ⟨a,b,c,d⟩ := assemble_spec hc l r e
  have m : Measurable forget := measurable_fst.fst.prodMk measurable_snd.fst
  unfold tripleRead
  rw [← Cube.map_map _ (measurable_assemble _) m]
  refine ⟨⟨c,a,b,?_⟩,d⟩
  let κ := (π.map forget).toMeasure
  change (κ.map (assemble A)).map (flip A) = κ.map (assemble A)
  rw [Measure.map_map (measurable_flip _) (measurable_assemble _)]
  by_cases emp : A = ∅
  · apply Measure.map_congr
    exact Eventually.of_forall fun z => by
      simp [emp,flip,second,assemble,bits]
  have sym : κ.map Prod.swap = κ := by
    change ((π.toMeasure.map forget).map Prod.swap) = _
    rw [Measure.map_map measurable_swap m]
    exact (Measure.map_map m measurable_swap).symm.trans
      (congrArg (fun q => (q.map forget).toMeasure) swap)
  have eq : flip A ∘ assemble A =ᵐ[κ] assemble A ∘ Prod.swap := by
    filter_upwards [e] with z hz
    have p := second_assemble (s := z.1) (t := z.2) hz.1
    rw [ite_eq_right emp] at p
    exact Prod.ext (congrArg (fun s : Sample => s.1) p) (by simp [flip,assemble,emp])
  rw [Measure.map_congr eq,← Measure.map_map (measurable_assemble _) measurable_swap,sym]

end Idempotent_Ultrafilters.Law.Orbit
