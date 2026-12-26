module

public import Idempotent_Ultrafilters.PrimaryExtraBlocks
public import Idempotent_Ultrafilters.PrimaryExtraSections

/-!
# Prefix-preserving changes of coordinates and Boolean duality

A head quantifier forms a countable union or intersection. One matrix,
one real parameter and one assignment supply all the sections, apart from
the index of the section itself.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Primary

open Formula

variable {U : Ultrafilter ℕ} {qs : List Bool} {D : Set ℕ → Prop}

/-- The continuous-map description uses the same prefix for any coding
of the countable domain by natural numbers. -/
theorem reindex_atPrefix_iff {I : Type} (e : I ≃ ℕ) (D : Set I → Prop) :
    AtPrefix qs U (fun A => D (e ⁻¹' A)) ↔
      ∃ F : List ℕ → (I → Bool) → ℕ → Bool, (∀ v, Continuous (F v)) ∧
        ∀ x, D (support x) ↔ QEval qs (fun v => support (F v x) ∈ U) := by
  rw [atPrefix_iff]
  constructor
  · rintro ⟨F,hf,he⟩
    refine ⟨fun v x => F v (x ∘ e.symm),
      fun v => (hf v).comp (continuous_pi fun i => continuous_apply (e.symm i)),?_⟩
    intro x
    have a : e ⁻¹' support (x ∘ e.symm) = support x := by
      ext i
      simp [support]
    rw [← a]
    exact he _
  · rintro ⟨F,hf,he⟩
    exact ⟨fun v x => F v (x ∘ e),
      fun v => (hf v).comp (continuous_pi fun i => continuous_apply (e i)),
      fun x => he (x ∘ e)⟩

/-- Dualize precisely the given quantifiers, negating the matrix. -/
theorem AtPrefix.compl (h : AtPrefix qs U D) : AtPrefix (qs.map Bool.not) U (fun X => ¬ D X) := by
  obtain ⟨f,B,v,hf,he⟩ := h
  refine ⟨f.neg,B,v,by rw [quantifiers,hf]; rfl,?_⟩
  intro x
  change (¬ D (support x)) ↔ _
  rw [he,eval_quantify,eval_quantify,QEval.neg]
  rfl

theorem atPrefix_compl_iff :
    AtPrefix (qs.map Bool.not) U (fun X => ¬ D X) ↔ AtPrefix qs U D := by
  refine ⟨fun h => ?_,AtPrefix.compl⟩
  simpa [Function.comp_def] using h.compl

def CommonSections (qs : List Bool) (U : Ultrafilter ℕ) (S : ℕ → Set ℕ → Prop) : Prop :=
  ∃ (f : Formula) (B : ℕ → ℕ) (v : List ℕ), f.quantifiers = [] ∧
    ∀ i x, S i (support x) ↔ (quantify qs f).eval U x B (i :: v)

theorem atPrefix_cons_iff (b : Bool) :
    AtPrefix (b :: qs) U D ↔
      ∃ S : ℕ → Set ℕ → Prop, CommonSections qs U S ∧
        ∀ X, D X ↔ if b then ∀ i, S i X else ∃ i, S i X := by
  constructor
  · rintro ⟨f,B,v,hf,he⟩
    refine ⟨fun i X => (quantify qs f).eval U (bits X) B (i :: v),
      ⟨f,B,v,hf,fun i x => by simp only [bits_support]⟩,?_⟩
    intro X
    have e := he (bits X)
    rw [support_bits] at e
    cases b
    · exact e
    · exact e.trans (eval_all ..)
  · rintro ⟨S,⟨f,B,v,hf,hs⟩,he⟩
    refine ⟨f,B,v,hf,?_⟩
    intro x
    rw [he]
    cases b
    · exact exists_congr fun i => hs i x
    · exact (forall_congr' fun i => hs i x).trans (eval_all ..).symm

end Idempotent_Ultrafilters.Primary
