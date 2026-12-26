module

public import Idempotent_Ultrafilters.LambdaBareSelect

/-! # Addition laws by internal induction -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

namespace Chain

variable (C)

@[simp] theorem zero_plus (i : C.Num) : C.plus C.zero i = i := by
  refine Checkable.induct (P := fun i => C.plus C.zero i = i)
    (((Poly.const _).plus Poly.last).eq Poly.last) (C.plus_zero _) ?_ i
  intro j h
  rw [plus_succ,h]

theorem succ_plus (i j : C.Num) : C.plus (C.succ i) j = C.succ (C.plus i j) := by
  refine Checkable.induct (P := fun j => C.plus (C.succ i) j = C.succ (C.plus i j))
    (((Poly.const _).plus Poly.last).eq ((Poly.const _).plus Poly.last).succ) ?_ ?_ j
  · simp
  intro k h
  rw [plus_succ,plus_succ,h]

theorem plus_assoc (i j k : C.Num) : C.plus (C.plus i j) k = C.plus i (C.plus j k) := by
  refine Checkable.induct (P := fun k => C.plus (C.plus i j) k = C.plus i (C.plus j k))
    (((Poly.const _).plus Poly.last).eq ((Poly.const _).plus ((Poly.const _).plus Poly.last))) ?_ ?_ k
  · simp
  intro n h
  rw [plus_succ,plus_succ,plus_succ,h]

theorem plus_comm (i j : C.Num) : C.plus i j = C.plus j i := by
  refine Checkable.induct (P := fun j => C.plus i j = C.plus j i)
    (((Poly.const _).plus Poly.last).eq (Poly.last.plus (.const _))) ?_ ?_ j
  · simp
  intro n h
  rw [plus_succ,succ_plus,h]

end Chain

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
