module

public import Idempotent_Ultrafilters.LambdaLowEval
public import Idempotent_Ultrafilters.LambdaLowSmall
public import Idempotent_Ultrafilters.LambdaLowEraseBase

/-! # Interpreting higher quantifiers by extensional threads -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

variable {rules : ArithmeticRules}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Filter Henkin

variable {C : Diagram (logic rules)}

def Force (C : Diagram (logic rules)) : {Γ : Ctx} → Assignment C.tower Γ → Form Γ → Prop
  | _, e, .eq x y => Link C N (e.eval x) (e.eval y)
  | _, _, .bot => False
  | _, e, .imp p q => Force C e p → Force C e q
  | _, e, .and p q => Force C e p ∧ Force C e q
  | _, e, .all t p => ∀ x : Thread C.tower t, Link C t x x → Force C (Assignment.cons x e) p
  | _, e, .ex t p => ∃ x : Thread C.tower t, Link C t x x ∧ Force C (Assignment.cons x e) p

variable {e f : Assignment C.tower Γ}

theorem Related.force (h : Related C e f) (p : Form Γ) : Force C e p ↔ Force C f p := by
  induction p with
  | eq x y =>
    simp only [Force]
    exact ⟨fun a => (h.val x).symm.trans (a.trans (h.val y)),
      fun a => (h.val x).trans (a.trans (h.val y).symm)⟩
  | bot => exact Iff.rfl
  | imp p q a b => exact imp_congr (a h) (b h)
  | and p q a b => exact and_congr (a h) (b h)
  | all t p ih => exact forall_congr' fun _ => forall_congr' fun d => ih (h.cons d)
  | ex t p ih => exact exists_congr fun _ => and_congr_right fun d => ih (h.cons d)

end Idempotent_Ultrafilters.Higher.Lambda.Low
