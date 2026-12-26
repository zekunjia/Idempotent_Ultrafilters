module

public import Idempotent_Ultrafilters.LambdaBareOrder

/-! # Iteration, differences and bounded coverage in the internal order -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

section
variable [C.Selects]

namespace Chain

variable (C)

def gap (x y : C.Num) := C.pick (fun z => C.plus x z = y)

@[simp] theorem gap_plus (x y : C.Num) : C.gap x (C.plus x y) = y := by
  apply C.cancel (a := x)
  exact Checkable.pick_spec (p := fun z => C.plus x z = C.plus x y)
    (((Poly.const _).plus Poly.last).eq (.const _)) ⟨y,rfl⟩

theorem fill {x y : C.Num} (h : C.Le x y) : C.plus x (C.gap x y) = y := by
  obtain ⟨z,rfl⟩ := h
  rw [gap_plus]

end Chain

theorem Poly.gap {x y : Args C Γ → C.Num} (hx : Poly C Γ x) (hy : Poly C Γ y) :
    Poly C Γ fun v => C.gap (x v) (y v) :=
  Checkable.pick (P := fun v z => C.plus (x v) z = y v)
    ((hx.wk.plus Poly.last).eq hy.wk)

end

theorem Poly.comp {f : C.Num → C.Num} (h : Poly C [N] fun v => f v.2)
    {a : Args C Γ → C.Num} (ha : Poly C Γ a) :
    Poly C Γ fun v => f (a v) := by
  apply h.pre (fun v => ((),a v))
  intro t w
  cases w with
  | zero => exact ha
  | succ w => exact nomatch w

namespace Chain

variable (C)

def repeatOp (f : C.Num → C.Num) (a i : C.Num) :=
  C.loop a (fun _ v => f v) i

@[simp] theorem repeat_zero (f : C.Num → C.Num) (a : C.Num) :
    C.repeatOp f a C.zero = a := C.loop_zero _ _

variable {C} {f : C.Num → C.Num}

theorem repeat_succ (h : Poly C [N] fun v => f v.2) (a i : C.Num) :
    C.repeatOp f a (C.succ i) = f (C.repeatOp f a i) :=
  C.loop_succ _ (f := fun _ v => f v)
    (Poly.comp (f := f) h Poly.last) _

end Chain

theorem Poly.repeatOp {f : C.Num → C.Num} (h : Poly C [N] fun v => f v.2)
    {a i : Args C Γ → C.Num} (ha : Poly C Γ a) (hi : Poly C Γ i) :
    Poly C Γ (fun v => C.repeatOp f (a v) (i v)) := by
  apply Poly.loop (f := fun _ _ x => f x) ha _ hi
  exact Poly.comp (f := f) h Poly.last

theorem Chain.repeat_succ_start {f : C.Num → C.Num} (h : Poly C [N] fun v => f v.2)
    (a i : C.Num) : C.repeatOp f a (C.succ i) = C.repeatOp f (f a) i := by
  refine Checkable.induct (P := fun i => C.repeatOp f a (C.succ i) = C.repeatOp f (f a) i)
    ((Poly.repeatOp (f := f) h (.const _) Poly.last.succ).eq
      (Poly.repeatOp (f := f) h (.const _) Poly.last)) ?_ ?_ i
  · rw [repeat_succ (f := f) h,repeat_zero,repeat_zero]
  intro j ih
  rw [repeat_succ (f := f) h,ih,repeat_succ (f := f) h]

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
