module

public import Idempotent_Ultrafilters.ProgramArithmeticOrder

/-! # Products and square intervals in numerical program models -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Model.Arithmetic

variable {A : Type} {M : Model A} (h : M.Arithmetic) {x y : A}
include h

theorem zero_times (x : A) : M.times M.zero x = M.zero := by
  refine h.induct (P := fun i => M.times M.zero i = M.zero)
    (((Computed.const _).times .id).eq (.const _)) (M.times_zero _) ?_ x
  intro i ih
  rw [M.times_succ,M.plus_zero,ih]

theorem succ_times (x y : A) : M.times (M.succ x) y = M.plus (M.times x y) y := by
  refine h.induct (P := fun i => M.times (M.succ x) i = M.plus (M.times x i) i)
    (((Computed.const _).times .id).eq (((Computed.const _).times .id).plus .id)) ?_ ?_ y
  · simp
  intro i ih
  rw [M.times_succ,ih,M.times_succ,M.plus_succ,M.plus_succ,h.plus_assoc,h.plus_comm i x,
    h.plus_assoc]

theorem times_comm (x y : A) : M.times x y = M.times y x := by
  refine h.induct (P := fun i => M.times x i = M.times i x)
    (((Computed.const _).times .id).eq (Computed.id.times (.const _))) ?_ ?_ y
  · rw [M.times_zero,h.zero_times]
  intro i ih
  rw [M.times_succ,ih,h.succ_times]

theorem times_plus (x y z : A) :
    M.times x (M.plus y z) = M.plus (M.times x y) (M.times x z) := by
  refine h.induct (P := fun i => M.times x (M.plus y i) = M.plus (M.times x y) (M.times x i))
    (((Computed.const _).times ((Computed.const _).plus .id)).eq
      ((Computed.const _).plus ((Computed.const _).times .id))) ?_ ?_ z
  · simp
  intro i ih
  rw [M.plus_succ,M.times_succ,ih,M.times_succ,h.plus_assoc]

theorem times_mono (e : M.Le x y) (a : A) : M.Le (M.times a x) (M.times a y) := by
  obtain ⟨z,rfl⟩ := (h.le_iff ..).mp e
  rw [h.times_plus]
  exact h.le_plus ..

theorem square_mono (e : M.Le x y) : M.Le (M.times x x) (M.times y y) := by
  apply h.trans (h.times_mono e x)
  rw [h.times_comm]
  exact h.times_mono e y

theorem square_succ (x : A) :
    M.times (M.succ x) (M.succ x) = M.succ (M.plus (M.times x x) (M.plus x x)) := by
  rw [M.times_succ,h.succ_times,M.plus_succ,h.plus_assoc]

theorem lt_square_succ (x : A) : M.Lt x (M.times (M.succ x) (M.succ x)) := by
  rw [h.square_succ,h.lt_succ_iff]
  exact h.trans (h.le_plus x x) (h.le_plus_right ..)

end Idempotent_Ultrafilters.Higher.PRCode.Model.Arithmetic
