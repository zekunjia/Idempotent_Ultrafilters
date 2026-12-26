module

public import Idempotent_Ultrafilters.LambdaArApprox
public import Idempotent_Ultrafilters.LambdaFixedTreeBridge

/-! # Closed disagreement schemes for arithmetic formulas and finite trees -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

/-- Universal closure, binding the most recently added variable first. -/
def close : {Γ : Ctx} → Form Γ → Form []
  | [], p => p
  | t::_, p => close (.all t p)

theorem generalize_all {rules : ArithmeticRules} {p : Form Γ} (d : Proof false [] p rules) :
    Proof false [] (close p) rules := by
  induction Γ with
  | nil => exact d
  | cons t _ ih => exact ih (Proof.gen (H := []) d)

theorem Arithmetic.closed {p : Form (R::Γ)} (a : Arithmetic p) (u : Term Γ F) :
    Proves [] (close (.imp (free u) (disagreement u p))) :=
  generalize_all (a.disagree u)

def treeSentence (k : ℕ) : Form [] :=
  let w : Term [R,F] F := .var (.succ .zero)
  let p : Form [R,R,F] := evalAt k (.succ .zero) .zero .zero
  .all F (.all R (.imp (free w) (disagreement w p)))

/-- The height is fixed externally. The labelling function and input
are quantified over the internal function domain. -/
theorem finite_trees (k : ℕ) : Proves [] (treeSentence k) := by
  have a : Arithmetic (evalAt (Γ := [R,R,F]) k (.succ .zero) .zero .zero) :=
    evalAt_arithmetic k _ _ .zero
  exact a.closed (.var (.succ .zero))

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
