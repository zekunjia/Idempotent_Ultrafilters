module

public import Idempotent_Ultrafilters.LambdaBareTab

/-! # Parameterized number recursion in a deciding model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

namespace Chain

variable (C)

def loop (a : C.Num) (f : C.Num → C.Num → C.Num) (i : C.Num) : C.Num :=
  apply C (C.recurse a (C.tab (fun k => C.tab (f k)))) i

@[simp] theorem loop_zero (a : C.Num) (f : C.Num → C.Num → C.Num) :
    C.loop a f C.zero = a := C.recurse_zero _ _

abbrev Step (f : C.Num → C.Num → C.Num) :=
  Poly C [N,N] fun v => f v.1.2 v.2

theorem loop_succ (a : C.Num) {f : C.Num → C.Num → C.Num} (hf : C.Step f) (i : C.Num) :
    C.loop a f (C.succ i) = f i (C.loop a f i) := by
  have h : Poly C [N] (fun v => C.tab (f v.2)) := Poly.tab hf
  unfold loop
  rw [recurse_succ,Poly.eval (u := fun j => C.tab (f j)) h,Poly.tab_eval (C := C) (Γ := [N]) (f := fun v => f v.2) hf ((),i)]

theorem succ_inj {x y : C.Num} (e : C.succ x = C.succ y) : x = y := by
  obtain ⟨s,rfl⟩ := embed_surjective C N x
  obtain ⟨t,rfl⟩ := embed_surjective C N y
  let d : Assignment C.tower [N,N] := Assignment.cons s (Assignment.cons t C.emptyAssignment)
  have h : C.Holds d (.imp (.eq (.succ (.var .zero)) (.succ (.var (.succ .zero))))
      (.eq (.var .zero) (.var (.succ .zero)))) := proof (H := []) (.injective _ _) (by simp)
  rw [holds_imp,holds_eq,holds_eq,val_succ,val_succ] at h
  exact h e

def one := C.succ C.zero

theorem one_ne_zero : C.one ≠ C.zero := C.succ_ne_zero _

end Chain

namespace Poly

theorem loop {a i : Args C Γ → C.Num} {f : Args C Γ → C.Num → C.Num → C.Num}
    (ha : Poly C Γ a) (hf : Poly C (N::N::Γ) fun v => f v.1.1 v.1.2 v.2) (hi : Poly C Γ i) :
    Poly C Γ fun v => C.loop (a v) (f v) (i v) := by
  have q : Poly C (N::Γ) fun v => C.tab (f v.1 v.2) := Poly.tab hf
  have h : Poly C Γ fun v => C.tab (fun k => C.tab (f v k)) := Poly.tab q
  exact (((Poly.const (C.val C.emptyAssignment Term.recConst)).app ha).app h).app hi

end Poly

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
