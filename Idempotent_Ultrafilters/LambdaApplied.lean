module

public import Idempotent_Ultrafilters.LambdaBracket
public import Idempotent_Ultrafilters.LambdaCompile

/-! # Applying an abstracted numerical term to the newest variable -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Arith

variable {Γ : Ctx}

theorem Term.newest {rules : ArithmeticRules} (a : Term (N :: Γ) N)
    {L : List (Form (N::Γ))} :
    Proof false L (.eq (a.lam.wk.app (.var .zero)) a) rules :=
  a.beta_newest

end Idempotent_Ultrafilters.Higher.Lambda
