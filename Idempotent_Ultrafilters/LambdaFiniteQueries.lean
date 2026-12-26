module

public import Idempotent_Ultrafilters.SatSentences
public import Idempotent_Ultrafilters.LambdaElementaryFrame
public import Idempotent_Ultrafilters.NumericalTableDomain
public import Idempotent_Ultrafilters.NumericalTableSyntax
public import Idempotent_Ultrafilters.NumericalTableSat

/-! # Coded disagreement under finite laws without truth sets -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Tables Chain

theorem Frame.standard_odd : FiniteTest.Standard oddTest := by
  intro x y z w
  change Nat.pair ((x + x + 1) % 2) ((x + x + 1) / 2) = Nat.pair 1 x
  exact congrArg₂ Nat.pair (by omega) (by omega)

def queryTests : List (Form []) :=
  [lambdaBase,lambdaSyntax,lambdaDomain,FiniteTest.lambdaForm Frame.oddTest]

theorem coded_from_finite_tests : Bare queryTests codedQueries := by
  apply (allLogic .recursion).complete
  intro (C : Chain .recursion) e prem
  have he : @e = @Chain.emptyAssignment .recursion C := by
    funext t v
    cases v
  subst e
  have b := (holds_lambdaBase C).mp (prem _ (by simp [queryTests]))
  have a := (holds_lambdaSyntax C).mp (prem _ (by simp [queryTests]))
  have d := (holds_lambdaDomain C).mp (prem _ (by simp [queryTests]))
  have o := (FiniteTest.holds_lambda C Frame.oddTest).mp (prem _ (by simp [queryTests]))
  let v := basicLaws b
  let : v.model.SyntaxLaws := ⟨fun _ => a⟩
  let : v.model.DomainLaws := ⟨fun _ => d⟩
  let : v.model.Odd := ⟨fun _ => o⟩
  exact v.coded _

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
