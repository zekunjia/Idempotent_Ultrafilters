module

public import Idempotent_Ultrafilters.FcSatisfaction

/-! # Instantiation and propositional rules in combinator structures -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {rules : ArithmeticRules}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace Chain

variable {C : Chain rules} {e : Assignment C.tower Γ} {p q : Form Γ}

theorem holds_iff : C.Holds e (p.iff q) ↔ (C.Holds e p ↔ C.Holds e q) := by
  rw [Form.iff,holds_and,holds_imp,holds_imp]
  tauto

theorem holds_or : C.Holds e (p.or q) ↔ (C.Holds e p ∨ C.Holds e q) := by
  rw [Form.or,holds_imp,holds_neg]
  tauto

theorem holds_subst (ρ : Sub Δ Γ) (r : Form Δ) :
    C.Holds e (r.subst ρ) ↔ C.Holds (e.pull ρ) r := by
  simp only [Holds,Assignment.subst]

theorem holds_inst (r : Form (σ::Γ)) (x : Term Γ σ) :
    C.Holds e (r.inst x) ↔ C.Holds (Assignment.cons (e.eval x) e) r := by
  simp only [Holds,Assignment.inst]

end Chain

end Idempotent_Ultrafilters.Higher.Fc.Henkin
