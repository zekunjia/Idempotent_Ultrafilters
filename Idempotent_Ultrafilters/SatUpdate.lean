module

public import Idempotent_Ultrafilters.SatUpdateOp
public import Idempotent_Ultrafilters.SatTrim
public import Idempotent_Ultrafilters.LambdaMuxCases

/-! # The compositional clauses of the simultaneous update -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable (C : Frame indexed)

theorem numeral_mono {m n : ℕ} (h : m ≤ n) : C.LE (C.numeral m) (C.numeral n) := by
  induction h with
  | refl => exact .refl _
  | step h ih => exact ih.trans (C.lt_succ _).le

theorem numeral_strict {m n : ℕ} (h : m < n) : C.LT (C.numeral m) (C.numeral n) :=
  (C.succ_le _ _).mp (C.numeral_mono h)

theorem below_numeral {x : C.Num} (n : ℕ) (d : C.LT x (C.numeral n)) :
    ∃ i, i < n ∧ x = C.numeral i := by
  induction n with
  | zero => exact (d (C.zero_le x)).elim
  | succ n ih =>
    by_cases e : C.LT x (C.numeral n)
    · obtain ⟨i,l,r⟩ := ih e
      exact ⟨i,Nat.lt_succ_of_lt l,r⟩
    have a : C.LE x (C.numeral n) :=
      (C.le_succ_split _ _ d.le).resolve_right (fun g => d (g.symm ▸ LE.refl _))
    exact ⟨n,Nat.lt_succ_self _,a.antisymm (not_not.mp e)⟩

variable (Y : C.Num → Prop) [C.DomainLaws]

theorem update_0 (t u s : C.Num) :
    C.update.eval Y (C.cell (C.pair (C.numeral 0) (C.pair t u)) s) ↔ C.tv s t = C.tv s u := by
  rw [update_cell]
  simp only [ite_true, left_pair, right_pair, tv_trim_0, tv_trim_0']

theorem update_1 (t u s : C.Num) :
    C.update.eval Y (C.cell (C.pair (C.numeral 1) (C.pair t u)) s) ↔
      C.LT (C.tv s t) (C.tv s u) := by
  rw [update_cell]
  simp [C.numeral_injective.eq_iff, -numeral_zero, tv_trim_1, tv_trim_1']

theorem update_pred (k t s : C.Num) (h : k = C.numeral 2 ∨ C.LE (C.numeral 6) k) :
    C.update.eval Y (C.cell (C.pair k t) s) ↔ Y (C.oracle (C.tv s t)) := by
  have ne (i : ℕ) (hi : i < 6) (hn : i ≠ 2) : k ≠ C.numeral i := by
    intro e
    rcases h with h|h
    · exact hn (C.numeral_injective (e.symm.trans h))
    · exact C.numeral_strict hi (e ▸ h)
  rw [update_cell]
  simp only [ite_eq_right (ne 0 (by decide) (by decide)), ite_eq_right (ne 1 (by decide) (by decide)),
    ite_eq_right (ne 3 (by decide) (by decide)), ite_eq_right (ne 4 (by decide) (by decide)),
    ite_eq_right (ne 5 (by decide) (by decide)), C.tv_trim_pred k t s h]

theorem update_3 (p s : C.Num) :
    C.update.eval Y (C.cell (C.pair (C.numeral 3) p) s) ↔ ¬ Y (C.cell p s) := by
  rw [update_cell]
  simp [C.numeral_injective.eq_iff, -numeral_zero, cell, trim_neg]

theorem update_4 (p q s : C.Num) :
    C.update.eval Y (C.cell (C.pair (C.numeral 4) (C.pair p q)) s) ↔
      Y (C.cell p s) ∧ Y (C.cell q s) := by
  rw [update_cell]
  simp [C.numeral_injective.eq_iff, -numeral_zero, cell, trim_left, trim_right]

theorem update_5 (i p s : C.Num) :
    C.update.eval Y (C.cell (C.pair (C.numeral 5) (C.pair i p)) s) ↔
      ∃ m, Y (C.cell p (C.put s i m)) := by
  rw [update_cell]
  simp [C.numeral_injective.eq_iff, -numeral_zero, cell, trim_quant]

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
