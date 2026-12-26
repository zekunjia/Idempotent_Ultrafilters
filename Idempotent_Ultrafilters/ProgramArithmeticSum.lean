module

public import Idempotent_Ultrafilters.ProgramArithmeticTests

/-! # Addition, truncated subtraction, and additive comparability -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Model.Arithmetic

variable {A : Type} {M : Model A} (h : M.Arithmetic)
include h

theorem succ_previous {a : A} (e : a ≠ M.zero) : M.succ (M.previous a) = a := by
  have d : ∀ i, i = M.zero ∨ M.succ (M.previous i) = i := by
    refine h.induct (P := fun i => i = M.zero ∨ M.succ (M.previous i) = i)
      ((Computed.id.eq (.const _)).or (Computed.id.prev.succ.eq .id)) (.inl rfl) ?_
    exact fun _ _ => .inr (congrArg _ (M.prev_succ _))
  exact (d a).resolve_left e

theorem branch_ne {a : A} (e : a ≠ M.zero) (x y : A) : M.branch a x y = y := by
  rw [← h.succ_previous e, M.branch_succ]

theorem zero_plus (x : A) : M.plus M.zero x = x := by
  refine h.induct (P := fun i => M.plus M.zero i = i)
    (((Computed.const _).plus .id).eq .id) (M.plus_zero _) ?_ x
  intro i ih
  rw [M.plus_succ,ih]

theorem succ_plus (x y : A) : M.plus (M.succ x) y = M.succ (M.plus x y) := by
  refine h.induct (P := fun i => M.plus (M.succ x) i = M.succ (M.plus x i))
    (((Computed.const _).plus .id).eq ((Computed.const _).plus .id).succ) ?_ ?_ y
  · simp
  intro i ih
  rw [M.plus_succ,ih,M.plus_succ]

theorem plus_comm (x y : A) : M.plus x y = M.plus y x := by
  refine h.induct (P := fun i => M.plus x i = M.plus i x)
    (((Computed.const _).plus .id).eq (Computed.id.plus (.const _))) ?_ ?_ y
  · rw [M.plus_zero,h.zero_plus]
  intro i ih
  rw [M.plus_succ,ih,h.succ_plus]

theorem plus_assoc (x y z : A) :
    M.plus (M.plus x y) z = M.plus x (M.plus y z) := by
  refine h.induct (P := fun i => M.plus (M.plus x y) i = M.plus x (M.plus y i))
    (((Computed.const _).plus .id).eq ((Computed.const _).plus ((Computed.const _).plus .id))) ?_ ?_ z
  · simp
  intro i ih
  rw [M.plus_succ,ih,M.plus_succ,M.plus_succ]

theorem cancel {a b c : A} (e : M.plus a b = M.plus a c) : b = c := by
  refine h.induct (P := fun i => M.plus i b = M.plus i c → b = c)
    (((Computed.id.plus (.const _)).eq (Computed.id.plus (.const _))).imp (.const _)) ?_ ?_ a e
  · rw [h.zero_plus,h.zero_plus]
    exact id
  intro i ih v
  rw [h.succ_plus,h.succ_plus] at v
  exact ih (h.injective v)

theorem plus_zero_iff (x y : A) : M.plus x y = M.zero ↔ x = M.zero ∧ y = M.zero := by
  constructor
  · intro e
    by_cases a : y = M.zero
    · rw [a,M.plus_zero] at e; exact ⟨e,a⟩
    rw [← h.succ_previous a,M.plus_succ] at e
    exact (h.nonzero _ e).elim
  · rintro ⟨rfl,rfl⟩
    exact M.plus_zero _

theorem zero_minus (x : A) : M.minus M.zero x = M.zero := by
  refine h.induct (P := fun i => M.minus M.zero i = M.zero)
    (((Computed.const _).minus .id).eq (.const _)) (M.minus_zero _) ?_ x
  intro i ih
  rw [M.minus_succ,ih,M.prev_zero]

theorem minus_plus (x y z : A) :
    M.minus x (M.plus y z) = M.minus (M.minus x y) z := by
  refine h.induct (P := fun i => M.minus x (M.plus y i) = M.minus (M.minus x y) i)
    (((Computed.const _).minus ((Computed.const _).plus .id)).eq
      ((Computed.const _).minus .id)) ?_ ?_ z
  · simp
  intro i ih
  rw [M.plus_succ,M.minus_succ,ih,M.minus_succ]

theorem plus_minus (x y : A) : M.minus (M.plus x y) y = x := by
  have commute (i j : A) : M.previous (M.minus i j) = M.minus (M.previous i) j := by
    refine h.induct (P := fun k => M.previous (M.minus i k) = M.minus (M.previous i) k)
      (((Computed.const _).minus .id).prev.eq ((Computed.const _).minus .id)) ?_ ?_ j
    · simp
    intro k ih
    rw [M.minus_succ,ih,M.minus_succ]
  refine h.induct (P := fun i => M.minus (M.plus x i) i = x)
    ((((Computed.const _).plus .id).minus .id).eq (.const _)) ?_ ?_ y
  · simp
  intro i ih
  rw [M.plus_succ,M.minus_succ,commute,M.prev_succ,ih]

theorem plus_minus_left (x y : A) : M.minus (M.plus x y) x = y := by
  rw [h.plus_comm,h.plus_minus]

theorem minus_self (x : A) : M.minus x x = M.zero := by
  simpa only [h.zero_plus] using h.plus_minus M.zero x

/-- A quantifier-free invariant supplies an explicit difference on one
side or the other. This needs no induction on an existential formula. -/
theorem difference (x y : A) :
    M.plus x (M.minus y x) = y ∨ M.plus y (M.minus x y) = x := by
  refine h.induct (P := fun i => M.plus i (M.minus y i) = y ∨ M.plus y (M.minus i y) = i)
    (((Computed.id.plus ((Computed.const _).minus .id)).eq (.const _)).or
      (((Computed.const _).plus (Computed.id.minus (.const _))).eq .id)) ?_ ?_ x
  · exact .inl (by rw [M.minus_zero,h.zero_plus])
  intro i ih
  have later (z : A) (hz : M.plus y z = i) :
      M.plus y (M.minus (M.succ i) y) = M.succ i := by
    rw [← hz,← M.plus_succ,h.plus_minus_left]
  rcases ih with e|e
  · by_cases a : M.minus y i = M.zero
    · rw [a,M.plus_zero] at e
      exact .inr (later M.zero (by rw [M.plus_zero,e]))
    exact .inl (by rw [M.minus_succ,h.succ_plus,← M.plus_succ,h.succ_previous a,e])
  exact .inr (later _ e)

end Idempotent_Ultrafilters.Higher.PRCode.Model.Arithmetic
