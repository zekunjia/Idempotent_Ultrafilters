module

public import Idempotent_Ultrafilters.ProgramDomainCounts

/-! # Every occurring index lies below the successor of the syntax code -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Model.Arithmetic

variable {A : Type} {M : Model A} (h : M.Arithmetic)
include h

theorem term_missing {p i : A} (lt : M.Lt p i) : M.termCount i p = M.zero := by
  refine h.strong (P := fun t => M.Lt t i → M.termCount i t = M.zero)
    ((Computed.id.lt (.const i)).imp ((Computed.binary PRCode.termCount
      (.const i) .id).eq (.const M.zero))) ?_ p lt
  intro x ih e
  obtain ⟨k,t,rfl⟩ : ∃ k t, M.pair k t = x := ⟨_,_,h.pair_left_right x⟩
  rw [h.termCount_pair]
  by_cases z : k = M.zero
  · have ne : i ≠ t := fun a => e (a.symm ▸ h.pair_right_le k t)
    simp only [ite_eq_left z,ite_eq_right ne]
  have u := h.operand t z
  have l := h.lt_of_le_of_lt (h.parts_le t).1 u
  have r := h.lt_of_le_of_lt (h.parts_le t).2 u
  have prev := fun j (a : M.Lt j (M.pair k t)) => ih j a (h.lt_of_le_of_lt (h.le_of_lt a) e)
  simp only [ite_eq_right z,prev _ u,prev _ l,prev _ r,M.plus_zero,ite_self]

theorem term_bound {p i : A} (a : M.termCount i p ≠ M.zero) : M.Le i p :=
  Classical.byContradiction fun e => a (h.term_missing e)

theorem free_missing {p i : A} (lt : M.Lt p i) : M.freeCount i p = M.zero := by
  refine h.strong (P := fun t => M.Lt t i → M.freeCount i t = M.zero)
    ((Computed.id.lt (.const i)).imp ((Computed.binary PRCode.freeCount
      (.const i) .id).eq (.const M.zero))) ?_ p lt
  intro x ih e
  obtain ⟨k,t,rfl⟩ : ∃ k t, M.pair k t = x := ⟨_,_,h.pair_left_right x⟩
  rw [h.freeCount_pair]
  have a := h.lt_of_le_of_lt (h.pair_right_le k t) e
  have b := h.lt_of_le_of_lt (h.parts_le t).1 a
  have c := h.lt_of_le_of_lt (h.parts_le t).2 a
  dsimp only
  rw [h.term_missing b,h.term_missing c,M.plus_zero]
  by_cases z : k = M.zero
  · simp only [ite_eq_left z]
  have u := h.operand t z
  have l := h.lt_of_le_of_lt (h.parts_le t).1 u
  have r := h.lt_of_le_of_lt (h.parts_le t).2 u
  simp only [ih _ u a,ih _ l b,ih _ r c,h.term_missing a,M.plus_zero,ite_self]

theorem free_bound {p i : A} (a : M.freeCount i p ≠ M.zero) : M.Le i p :=
  Classical.byContradiction fun e => a (h.free_missing e)

end Idempotent_Ultrafilters.Higher.PRCode.Model.Arithmetic
