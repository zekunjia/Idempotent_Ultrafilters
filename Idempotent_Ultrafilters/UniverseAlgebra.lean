module

public import Idempotent_Ultrafilters.RawAdjoin
public import Mathlib.Data.Set.SymmDiff

/-! # Boolean operations on internal reals and relative ultrafilter tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {A B : Set ℕ}

theorem empty_real (h : TransitiveZF M) : ∅ ∈ reals M := by
  rw [mem_reals,real_empty]
  exact h.empty

theorem univ_real (h : TransitiveZF M) : Set.univ ∈ reals M := by
  simpa using compl_mem_reals h (empty_real h)

theorem union_real (h : TransitiveZF M) (ha : A ∈ reals M) (hb : B ∈ reals M) :
    A ∪ B ∈ reals M := by
  simpa using compl_mem_reals h (inter_mem_reals h (compl_mem_reals h ha) (compl_mem_reals h hb))

theorem diff_real (h : TransitiveZF M) (ha : A ∈ reals M) (hb : B ∈ reals M) :
    A \ B ∈ reals M := inter_mem_reals h ha (compl_mem_reals h hb)

theorem symm_real (h : TransitiveZF M) (ha : A ∈ reals M) (hb : B ∈ reals M) :
    symmDiff A B ∈ reals M := by
  rw [Set.symmDiff_def]
  exact union_real h (diff_real h ha hb) (diff_real h hb ha)

theorem free_disjoint {S U : Mixed.Family} (h : Mixed.FreeOn S U)
    {A B : Set ℕ} (ha : A ∈ U) (hb : B ∈ U) : ∃ x, x ∈ A ∧ x ∈ B :=
  Set.nonempty_iff_ne_empty.mpr (show A ∩ B ≠ ∅ from fun e => h.empty (e ▸ h.inter ha hb))

theorem free_union {S U : Mixed.Family} (h : Mixed.FreeOn S U) {A B : Set ℕ}
    (ha : A ∈ S) (hb : B ∈ S) (hu : A ∪ B ∈ U) : A ∈ U ∨ B ∈ U := by
  rcases h.either A ha with e | e
  · exact Or.inl e
  · exact Or.inr (h.upward (h.inter hu e) hb (fun _ t => t.1.resolve_left t.2))

end Idempotent_Ultrafilters.Universe
