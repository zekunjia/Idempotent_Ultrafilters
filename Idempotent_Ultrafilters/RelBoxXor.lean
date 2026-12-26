module

public import Idempotent_Ultrafilters.RelBox

/-! # Additivity of internal ultrafilter characters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set
open scoped symmDiff

variable {M : Set V} {u : Mixed.Family}

theorem IsUF.mem_xor (hu : IsUF M u) (h : TransitiveZF M) {A B : Set ℕ}
    (ha : A ∈ reals M) (hb : B ∈ reals M) : A ∆ B ∈ u ↔ ¬ (A ∈ u ↔ B ∈ u) := by
  have test (X : Set ℕ) (hx : X ∈ reals M) : {i | i ∈ X ↔ X ∈ u} ∈ u := by
    by_cases e : X ∈ u
    · simp only [e,iff_true,ofPred_mem_eq]
    · have eq : {i | i ∈ X ↔ X ∈ u} = Xᶜ := by simp [e,compl_def]
      exact eq.symm ▸ (hu.compl_iff hx).mpr e
  obtain ⟨i,hi⟩ := hu.nonempty (hu.inter (test _ (symm_real h ha hb))
    (hu.inter (test _ ha) (test _ hb)))
  rw [← show i ∈ A ∆ B ↔ A ∆ B ∈ u from hi.1,mem_symmDiff,
    show i ∈ A ↔ A ∈ u from hi.2.1,show i ∈ B ↔ B ∈ u from hi.2.2]
  tauto

end Idempotent_Ultrafilters.Universe.Rel
