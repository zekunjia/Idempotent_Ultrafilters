module

public import Idempotent_Ultrafilters.ProgramArithmeticHistory
public import Idempotent_Ultrafilters.ProgramArithmeticStandard
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Storage bounds from occurrence multiplicities -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

/-- Sum the indices, with multiplicities, through the indicated exclusive bound.
The first input of c is the variable index and the second the expression code. -/
def weight (c : PRCode 2) : PRCode 2 :=
  byRight .zero (add.at2 (.get 1) (mul.at2 (.get 0) (c.at2 (.get 0) (.get 2))))

namespace Model

variable {A : Type} (M : Model A) (c : PRCode 2)

def weight := M.binary (PRCode.weight c)

theorem weight_zero (x : A) : M.weight c x M.zero = M.zero :=
  (M.byRight_zero ..).trans (M.run_zero _)

theorem weight_succ (x i : A) : M.weight c x (M.succ i) =
    M.plus (M.weight c x i) (M.times i (M.binary c i x)) := by
  unfold weight PRCode.weight
  rw [M.byRight_succ,ternary,M.run_at2,M.run_at2,M.run_at2,M.run_get,M.run_get,M.run_get]
  rfl

theorem Arithmetic.weight_bound {M : Model A} (h : M.Arithmetic) {x i : A}
    (hi : M.binary c i x ≠ M.zero) (n : A) (lt : M.Lt i n) : M.Le i (M.weight c x n) := by
  have w : M.Computed (M.weight c x) := Computed.binary (PRCode.weight c) (.const _) .id
  refine h.induct (P := fun k => M.Lt i k → M.Le i (M.weight c x k))
    (((Computed.const i).lt .id).imp ((Computed.const i).le w)) ?_ ?_ n lt
  · intro bad
    exact (bad (h.zero_le _)).elim
  intro k ih le
  rw [M.weight_succ]
  by_cases eq : i = k
  · subst k
    have u := h.times_mono ((h.one_le _).mpr hi) i
    rw [one,M.times_succ,M.times_zero,h.zero_plus] at u
    exact h.trans u (h.le_plus_right ..)
  exact h.trans (ih (h.lt_of_ne ((h.lt_succ_iff ..).mp le) eq)) (h.le_plus ..)

end Model

theorem std_weight (c : PRCode 2) (x n : ℕ) :
    standard.weight c x n = ∑ i ∈ Finset.range n, i * standard.binary c i x := by
  induction n with
  | zero => rw [← std_zero,standard.weight_zero]; simp
  | succ k ih =>
    rw [Finset.sum_range_succ,← std_succ k,standard.weight_succ,std_plus,std_times,ih]

theorem sum_occurrences (l : List ℕ) (n : ℕ) (hl : ∀ a ∈ l, a < n) :
    (∑ i ∈ Finset.range n, i * l.count i) = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := hl a List.mem_cons_self
    simp only [List.count_cons,beq_iff_eq,Nat.mul_add,mul_ite,mul_one,Nat.mul_zero,
      Finset.sum_add_distrib,List.sum_cons]
    rw [ih (fun _ i => hl _ (List.mem_cons_of_mem _ i)), Finset.sum_ite_eq,ite_eq_left
      (Finset.mem_range.mpr h),Nat.add_comm]

end Idempotent_Ultrafilters.Higher.PRCode
