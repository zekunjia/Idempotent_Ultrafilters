module

public import Idempotent_Ultrafilters.ProgramClip

/-! # Subformula and atomic laws for the assignment restriction program -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Model.Arithmetic

variable {A : Type} {M : Model A} (h : M.Arithmetic)
include h

theorem trim_self (p s : A) : M.trim p (M.trim p s) = M.trim p s := h.trim_sub s fun _ => id

theorem trim_neg (p s : A) :
    M.trim p (M.trim (M.pair (M.num 3) p) s) = M.trim p s := by
  refine h.trim_sub s fun i a => ?_
  simpa [h.freeCount_pair,h.num_injective.eq_iff,show M.num 3 ≠ M.zero from h.nonzero _] using a

theorem trim_both (p q s : A) :
    let a := M.trim (M.pair (M.num 4) (M.pair p q)) s
    M.trim p a = M.trim p s ∧ M.trim q a = M.trim q s := by
  have e (i : A) : M.freeCount i (M.pair (M.num 4) (M.pair p q)) = M.zero ↔
      M.freeCount i p = M.zero ∧ M.freeCount i q = M.zero := by
    simp [h.freeCount_pair,h.num_injective.eq_iff,h.left_pair,h.right_pair,
      show M.num 4 ≠ M.zero from h.nonzero _,h.plus_zero_iff]
  exact ⟨h.trim_sub s fun i d g => d ((e i).mp g).1,
    h.trim_sub s fun i d g => d ((e i).mp g).2⟩

theorem trim_left (p q s : A) :
    M.trim p (M.trim (M.pair (M.num 4) (M.pair p q)) s) = M.trim p s :=
  (h.trim_both p q s).1

theorem trim_right (p q s : A) :
    M.trim q (M.trim (M.pair (M.num 4) (M.pair p q)) s) = M.trim q s :=
  (h.trim_both p q s).2

theorem trim_quant (i p s m : A) :
    M.trim p (M.put (M.trim (M.pair (M.num 5) (M.pair i p)) s) (M.pair i m)) =
      M.trim p (M.put s (M.pair i m)) := by
  apply h.trim_congr
  intro j e
  by_cases a : j = i
  · rw [a,h.hist_eq,h.hist_eq]
  rw [h.hist_ne _ _ _ a,h.hist_ne _ _ _ a]
  apply h.trim_entry
  simpa [h.freeCount_pair,h.num_injective.eq_iff,h.left_pair,h.right_pair,
    show M.num 5 ≠ M.zero from h.nonzero _,a] using e

theorem tv_trim_binary {k : A} (hk : k = M.zero ∨ k = M.num 1) (t u s : A) :
    let a := M.trim (M.pair k (M.pair t u)) s
    M.tv a t = M.tv s t ∧ M.tv a u = M.tv s u := by
  have e (i : A) : M.freeCount i (M.pair k (M.pair t u)) = M.zero ↔
      M.termCount i t = M.zero ∧ M.termCount i u = M.zero := by
    rw [h.freeCount_pair]
    rcases hk with a|a
    · simp only [h.left_pair,h.right_pair,ite_eq_left a,h.plus_zero_iff]
    · simp only [h.left_pair,h.right_pair,ite_eq_left a,ite_self,h.plus_zero_iff]
  exact ⟨h.tv_congr fun i d => h.trim_entry s fun g => d ((e i).mp g).1,
    h.tv_congr fun i d => h.trim_entry s fun g => d ((e i).mp g).2⟩

theorem tv_trim_0 (t u s : A) :
    M.tv (M.trim (M.pair (M.num 0) (M.pair t u)) s) t = M.tv s t :=
  (h.tv_trim_binary (.inl rfl) t u s).1

theorem tv_trim_0' (t u s : A) :
    M.tv (M.trim (M.pair (M.num 0) (M.pair t u)) s) u = M.tv s u :=
  (h.tv_trim_binary (.inl rfl) t u s).2

theorem tv_trim_1 (t u s : A) :
    M.tv (M.trim (M.pair (M.num 1) (M.pair t u)) s) t = M.tv s t :=
  (h.tv_trim_binary (.inr rfl) t u s).1

theorem tv_trim_1' (t u s : A) :
    M.tv (M.trim (M.pair (M.num 1) (M.pair t u)) s) u = M.tv s u :=
  (h.tv_trim_binary (.inr rfl) t u s).2

theorem num_le {x y : ℕ} (a : x ≤ y) : M.Le (M.num x) (M.num y) := by
  induction a with
  | refl => exact h.le_self _
  | step a ih => exact h.trans ih (h.le_succ _)

theorem tv_trim_pred (k t s : A) (hk : k = M.num 2 ∨ M.Le (M.num 6) k) :
    M.tv (M.trim (M.pair k t) s) t = M.tv s t := by
  apply h.tv_congr
  intro i a
  apply h.trim_entry
  rw [h.freeCount_pair]
  rcases hk with rfl|hi
  · simpa [h.num_injective.eq_iff,show M.num 2 ≠ M.zero from h.nonzero _] using a
  have no (n : ℕ) (e : n ≤ 5) : k ≠ M.num n := fun eq =>
    h.lt_succ (M.num 5) (h.trans hi (eq.symm ▸ h.num_le e))
  have z : k ≠ M.zero := no 0 (by decide)
  simpa only [ite_eq_right z,ite_eq_right (no 1 (by decide)),ite_eq_right (no 3 (by decide)),
    ite_eq_right (no 4 (by decide)),ite_eq_right (no 5 (by decide))] using a

end Idempotent_Ultrafilters.Higher.PRCode.Model.Arithmetic
