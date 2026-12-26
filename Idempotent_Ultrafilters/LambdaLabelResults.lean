module

public import Idempotent_Ultrafilters.LambdaCompileStandard
public import Idempotent_Ultrafilters.LambdaSKResults

/-! # A common fixed-height compiler for both term grammars -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

/-- A single label expression suffices before translation to either
strict three-sort terms or finite-type combinators. Both presentations
use exactly the recursion programs of the comparison theorems. -/
theorem Arithmetic.compile_presented {p : Form (R::Γ)} (h : Arithmetic p)
    (c : Strict.SmallCtx Γ) :
    ∃ k : ℕ, ∃ t : Term (N::Γ) N, ArTerm t ∧
      Strict.Derive [] (Strict.present (TreeCode.statement p k t.lam)) ∧
      SK.Derive [] (SK.present (TreeCode.statement p k t.lam)) := by
  obtain ⟨k,t,a,d⟩ := h.compile_low c
  exact ⟨k,t,a,Strict.normalize d,SK.compile d.toProves⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
