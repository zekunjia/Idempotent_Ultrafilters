module

public import Idempotent_Ultrafilters.LambdaLowObserve
public import Idempotent_Ultrafilters.LambdaQuotient
public import Idempotent_Ultrafilters.LambdaLimitRules
public import Idempotent_Ultrafilters.LambdaCompleteness
public import Idempotent_Ultrafilters.LambdaQuantifiers

/-! # Agreement under all numerical observations along a diagram -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

variable {rules : ArithmeticRules}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Filter Henkin

variable {C : Diagram (logic rules)}

def Seen (C : Diagram (logic rules)) (x y : Thread C.tower σ) :=
  ∀ᶠ n in atTop, Observe rules (C.stage n).hyp (x.val n) (y.val n)

namespace Seen

variable {x y z : Thread C.tower σ} {a b : Thread C.tower N}

theorem refl (x : Thread C.tower σ) : Seen C x x :=
  Eventually.of_forall fun _ => .refl _

theorem symm (h : Seen C x y) : Seen C y x := h.mono fun _ e => e.sym

theorem trans (h : Seen C x y) (d : Seen C y z) : Seen C x z :=
  (h.and d).mono fun _ e => e.1.trans e.2

theorem fn {f g : Thread C.tower (σ ⇒ₜ τ)} (h : Seen C f g) (x : Thread C.tower σ) :
    Seen C (f.app x) (g.app x) :=
  h.mono fun n e => e.fn (x.val n)

theorem arg (h : Seen C x y) (f : Thread C.tower (σ ⇒ₜ τ)) :
    Seen C (f.app x) (f.app y) :=
  h.mono fun n e => e.arg (f.val n)

theorem of_eq (h : ∀ᶠ n in atTop, Derive rules (C.stage n).hyp (.eq (a.val n) (b.val n))) :
    Seen C a b := h.mono fun _ e => Observe.of_small (σ := N) (.inl rfl) e

theorem test (h : Seen C a b) :
    ∀ᶠ n in atTop, Derive rules (C.stage n).hyp (.eq (a.val n) (b.val n)) :=
  h.mono fun _ e => e.test

end Seen

end Idempotent_Ultrafilters.Higher.Lambda.Low
