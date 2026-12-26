module

public import Idempotent_Ultrafilters.SatNum
public import Idempotent_Ultrafilters.LambdaRankedBase

/-! # Compositional satisfaction on exactly the free variables -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable (C : Frame indexed)

/-- The formula determines the domain of the finite assignment. -/
def satAt (T : C.Real) (p s : C.Num) : Prop := C.column T p (C.trim p s)

structure Clauses (A : C.Num → Prop) (T : C.Real) : Prop where
  eqn : ∀ t u s, C.satAt T (C.pair (C.numeral 0) (C.pair t u)) s ↔ C.tv s t = C.tv s u
  less : ∀ t u s, C.satAt T (C.pair (C.numeral 1) (C.pair t u)) s ↔ C.LT (C.tv s t) (C.tv s u)
  pred : ∀ k t s, k = C.numeral 2 ∨ C.LE (C.numeral 6) k →
    (C.satAt T (C.pair k t) s ↔ A (C.tv s t))
  neg : ∀ p s, C.satAt T (C.pair (C.numeral 3) p) s ↔ ¬ C.satAt T p s
  both : ∀ p q s, C.satAt T (C.pair (C.numeral 4) (C.pair p q)) s ↔
    C.satAt T p s ∧ C.satAt T q s
  quant : ∀ i p s, C.satAt T (C.pair (C.numeral 5) (C.pair i p)) s ↔
    ∃ m, C.satAt T p (C.put s i m)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
