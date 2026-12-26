module

public import Idempotent_Ultrafilters.ArithmeticBaireFormula
public import Idempotent_Ultrafilters.NumericalBits

/-! # Binary representatives of entire coded tracks -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace Henkin.BaireScheme

open Chain

variable {rules : ArithmeticRules} {C : Chain rules} {idx : Bool}
  (v : C.Framed idx) (e : Assignment C.tower Γ)

include v in
theorem columns {Y : v.model.Num → v.model.Num → Prop} (d : Frame.Binary v.model Y) :
    ∃ t : Thread C.tower R, v.model.Bits (embed C t) ∧ v.model.column (embed C t) = Y := by
  obtain ⟨T,b,a⟩ := Frame.Numeric.bits (P := fun j => Y (v.model.left j) (v.model.right j))
    (d.on Frame.Poly.last.left Frame.Poly.last.right)
  obtain ⟨t,rfl⟩ := embed_surjective C R T
  refine ⟨t,b,?_⟩
  funext i z
  exact propext ((a _).trans (by simp))

end Henkin.BaireScheme

end Idempotent_Ultrafilters.Higher.Lambda
