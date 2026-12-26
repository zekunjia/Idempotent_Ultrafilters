module

public import Idempotent_Ultrafilters.LambdaSatisfaction

/-! # Instantiation and propositional rules in the limit -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace Diagram

variable {S : Logic} {C : Diagram S} {e : Assignment C.tower Γ} {p q : Form Γ}

theorem holds_iff : C.Holds e (p.iff q) ↔ (C.Holds e p ↔ C.Holds e q) := by
  rw [Form.iff,holds_and,holds_imp,holds_imp]
  tauto

theorem holds_or : C.Holds e (p.or q) ↔ (C.Holds e p ∨ C.Holds e q) := by
  rw [Form.or,holds_imp,holds_neg]
  tauto

theorem holds_subst (ρ : Subst Δ Γ) (r : Form Δ) :
    C.Holds e (r.subst ρ) ↔ C.Holds (e.pull ρ) r := by
  simp only [Holds,Assignment.subst]

theorem holds_inst (r : Form (σ::Γ)) (x : Term Γ σ) :
    C.Holds e (r.inst x) ↔ C.Holds (Assignment.cons (e.eval x) e) r := by
  simp only [Holds,Assignment.inst]

end Diagram

namespace Chain

export Diagram (holds_iff holds_or holds_subst holds_inst)

end Chain

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
