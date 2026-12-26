module

public import Idempotent_Ultrafilters.LambdaBareFold

/-! # Iterating successor without numerical equation schemes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

namespace Chain

variable (C)

def plus (i j : C.Num) := C.loop i (fun _ k => C.succ k) j

@[simp] theorem plus_zero (i : C.Num) : C.plus i C.zero = i := C.loop_zero ..

theorem plus_succ (i j : C.Num) : C.plus i (C.succ j) = C.succ (C.plus i j) :=
  C.loop_succ _ (f := fun _ k => C.succ k) Poly.last.succ _

end Chain

theorem Poly.plus {x y : Args C Γ → C.Num} (hx : Poly C Γ x) (hy : Poly C Γ y) :
    Poly C Γ fun v => C.plus (x v) (y v) :=
  Poly.loop (f := fun _ _ k => C.succ k) hx Poly.last.succ hy

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
