module

public import Idempotent_Ultrafilters.FairMask
public import Idempotent_Ultrafilters.ProjectiveCoords

/-! # Initial law on the coordinates before adding terms -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law.Cube

open Filter MeasureTheory Set

variable {I G Z E γ : Type*}

def baseEquiv : Z ≃ coords Z G (∅ : Set I) where
  toFun := baseIndex ∅
  invFun
    | ⟨.inl z,_⟩ => z
    | ⟨.inr _,h⟩ => False.elim h
  left_inv _ := rfl
  right_inv := by
    rintro ⟨(z|p),h⟩
    · rfl
    · exact False.elim h

theorem System.initial_law {S : System (Z ⊕ G × I) E γ} {v : Filter ℕ}
    (hv : ∀ H ∈ v, H.Infinite)
    (ha : S.admissible (coords Z G ∅))
    (hn : ∀ e, S.owner e ∉ coords Z G ∅)
    (ht : ∀ a, ∃ d : Z → Bool, ∀ x z,
      S.act (coords Z G ∅) a x (baseIndex ∅ z) = (x (baseIndex ∅ z) ^^ d z)) :
    ∃ ν : Distribution (coords Z G (∅ : Set I)),
      S.Good v _ ν ∧ marginal ν (baseIndex ∅) = fair := by
  let e : Z ≃ coords Z G (∅ : Set I) := baseEquiv
  let ν := marginal fair e.symm
  refine ⟨ν,⟨ha,fun a => ?_,?_⟩,?_⟩
  · obtain ⟨d,hd⟩ := ht a
    let f := fun (x : Z → Bool) z => x z ^^ d z
    have hf : Measurable f := Measurable.of_eval fun i =>
      (measurable_of_countable (f := fun b => b ^^ d i)).comp (measurable_pi_apply i)
    have he : S.act (coords Z G ∅) a ∘ cut e.symm = cut e.symm ∘ f := by
      funext x y
      obtain ⟨z,rfl⟩ := e.surjective y
      simp only [Function.comp_apply,cut,Equiv.symm_apply_apply]
      exact hd (x ∘ e.symm) z
    apply ProbabilityMeasure.toMeasure_injective
    unfold ν marginal
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      Measure.map_map (S.measurable _ ha a) (cut_measurable _),he,
      ← Measure.map_map (cut_measurable _) hf]
    have h : (fair : ProbabilityMeasure (Z → Bool)).val.map f = fair.val :=
      congrArg Subtype.val (fair_invariant d)
    exact congrArg (Measure.map (cut e.symm)) h
  · intro H hH A
    exact Eventually.of_forall fun _ b => by
      obtain ⟨n,hn',hb⟩ := (hv H hH).exists_gt b
      exact ⟨n,hn',hb,fun i _ => (hn i.val i.property).elim⟩
  · change marginal (marginal fair e.symm) e = _
    rw [marginal_comp,Equiv.symm_comp_self]
    exact ProbabilityMeasure.toMeasure_injective (Measure.map_id (μ := fair.val))

end Idempotent_Ultrafilters.Law.Cube
