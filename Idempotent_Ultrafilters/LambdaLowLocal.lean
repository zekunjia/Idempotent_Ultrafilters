module

public import Idempotent_Ultrafilters.LambdaLowForce

/-! # The extension leaves low-sort truth unchanged -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

variable {rules : ArithmeticRules}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Filter Henkin

variable {C : Diagram (logic rules)}

variable {e : Assignment C.tower Γ} {p : Form Γ}

theorem LocalForm.force (a : LocalForm p) : Force C e p ↔ C.Holds e p := by
  induction p with
  | eq x y =>
    rw [Force,Link]
    exact ⟨fun h => h.test,fun h => Seen.of_eq h⟩
  | bot => exact iff_of_false (by rw [Force]; exact not_false) Diagram.holds_bot
  | imp p q ih jh =>
    rw [Force,Diagram.holds_imp]
    exact imp_congr (ih a.1) (jh a.2)
  | and p q ih jh =>
    rw [Force,Diagram.holds_and]
    exact and_congr (ih a.1) (jh a.2)
  | all t p ih =>
    rw [LocalForm] at a
    rw [Force,Diagram.holds_all a.1]
    apply forall_congr'
    intro x
    exact ⟨fun d => (ih a.2).mp (d (Link.of_small a.1 x)),fun d _ => (ih a.2).mpr d⟩
  | ex t p ih =>
    rw [LocalForm] at a
    rw [Force,Diagram.holds_ex a.1]
    apply exists_congr
    intro x
    exact ⟨fun d => (ih a.2).mp d.2,fun d => ⟨Link.of_small a.1 x,(ih a.2).mpr d⟩⟩

end Idempotent_Ultrafilters.Higher.Lambda.Low
