module

public import Idempotent_Ultrafilters.ProgramArithmeticSum

/-! # Order and differences in an arbitrary numerical program model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Model.Arithmetic

variable {A : Type} {M : Model A} (h : M.Arithmetic) {x y z : A}
include h

theorem le_self (x : A) : M.Le x x := h.minus_self x
theorem zero_le (x : A) : M.Le M.zero x := h.zero_minus x

theorem le_plus (x y : A) : M.Le x (M.plus x y) := by
  unfold Le
  rw [h.minus_plus,h.minus_self,h.zero_minus]

theorem restore (e : M.Le x y) : M.plus x (M.minus y x) = y := by
  rcases h.difference x y with a|a
  · exact a
  rw [show M.minus x y = M.zero from e,M.plus_zero] at a
  rw [a,h.minus_self,M.plus_zero]

theorem le_iff (x y : A) : M.Le x y ↔ ∃ a, M.plus x a = y := by
  refine ⟨fun e => ⟨_,h.restore e⟩,?_⟩
  rintro ⟨a,rfl⟩
  exact h.le_plus ..

theorem trans (e : M.Le x y) (d : M.Le y z) : M.Le x z := by
  obtain ⟨a,rfl⟩ := (h.le_iff ..).mp e
  obtain ⟨b,rfl⟩ := (h.le_iff ..).mp d
  rw [h.plus_assoc]
  exact h.le_plus ..

theorem antisymm (e : M.Le x y) (d : M.Le y x) : x = y := by
  simpa only [show M.minus y x = M.zero from d, M.plus_zero] using h.restore e

theorem total (x y : A) : M.Le x y ∨ M.Le y x :=
  (h.difference x y).imp (fun e => (h.le_iff ..).mpr ⟨_,e⟩) (fun e => (h.le_iff ..).mpr ⟨_,e⟩)

theorem le_succ (x : A) : M.Le x (M.succ x) :=
  (h.le_iff ..).mpr ⟨M.one, by rw [one,M.plus_succ,M.plus_zero]⟩

theorem lt_succ (x : A) : M.Lt x (M.succ x) := by
  intro e
  have a := h.antisymm e (h.le_succ x)
  exact h.nonzero M.zero (h.cancel (a := x) (by rw [M.plus_succ,M.plus_zero,a]))

theorem succ_le (x y : A) : M.Le (M.succ x) y ↔ M.Lt x y := by
  constructor
  · exact fun e d => h.lt_succ x (h.trans e d)
  intro l
  have a := (h.total x y).resolve_right l
  have b : M.minus y x ≠ M.zero := l
  apply (h.le_iff ..).mpr
  exact ⟨M.previous (M.minus y x),by rw [h.succ_plus,← M.plus_succ,h.succ_previous b,h.restore a]⟩

theorem succ_le_succ (x y : A) : M.Le (M.succ x) (M.succ y) ↔ M.Le x y := by
  rw [h.le_iff,h.le_iff]
  exact exists_congr fun i => by rw [h.succ_plus,h.injective.eq_iff]

theorem lt_succ_iff (x y : A) : M.Lt x (M.succ y) ↔ M.Le x y := by
  rw [← h.succ_le,h.succ_le_succ]

theorem split (e : M.Le x (M.succ y)) : M.Le x y ∨ x = M.succ y := by
  by_cases d : M.Le x y
  · exact .inl d
  exact .inr (h.antisymm e ((h.succ_le ..).mpr d))

theorem lt_iff (x y : A) : M.Lt x y ↔ M.Le x y ∧ ¬ M.Le y x :=
  ⟨fun d => ⟨(h.total x y).resolve_right d,d⟩, fun d => d.2⟩

open Classical in
@[instance_reducible] noncomputable def order : LinearOrder A where
  le := M.Le
  lt := M.Lt
  le_refl := h.le_self
  le_trans _ _ _ := h.trans
  le_antisymm _ _ := h.antisymm
  le_total := h.total
  lt_iff_le_not_ge := h.lt_iff
  toDecidableLE := fun _ _ => propDecidable _
  toDecidableEq := fun _ _ => propDecidable _
  toDecidableLT := fun _ _ => propDecidable _

theorem plus_le_plus_left (a x y : A) : M.Le (M.plus a x) (M.plus a y) ↔ M.Le x y := by
  rw [h.le_iff,h.le_iff]
  exact exists_congr fun i => by rw [h.plus_assoc]; exact ⟨h.cancel,congrArg _⟩

theorem plus_le_plus_right (x y a : A) : M.Le (M.plus x a) (M.plus y a) ↔ M.Le x y := by
  rw [h.plus_comm x a,h.plus_comm y a,h.plus_le_plus_left]

theorem plus_lt_plus_left (a x y : A) : M.Lt (M.plus a x) (M.plus a y) ↔ M.Lt x y :=
  not_congr (h.plus_le_plus_left ..)

theorem plus_lt_plus_right (x y a : A) : M.Lt (M.plus x a) (M.plus y a) ↔ M.Lt x y :=
  not_congr (h.plus_le_plus_right ..)

theorem le_plus_right (x y : A) : M.Le y (M.plus x y) := by
  rw [h.plus_comm]
  exact h.le_plus ..

theorem lt_of_le_of_lt (a : M.Le x y) (b : M.Lt y z) : M.Lt x z := fun c => b (h.trans c a)

theorem lt_of_lt_of_le (a : M.Lt x y) (b : M.Le y z) : M.Lt x z := fun c => a (h.trans b c)

theorem prev_bound (x : A) : M.Le (M.previous x) x := by
  by_cases e : x = M.zero
  · rw [e,M.prev_zero]; exact h.zero_le _
  exact h.trans (h.le_succ _) ((h.succ_previous e).symm ▸ h.le_self _ : M.Le (M.succ (M.previous x)) x)

end Idempotent_Ultrafilters.Higher.PRCode.Model.Arithmetic
