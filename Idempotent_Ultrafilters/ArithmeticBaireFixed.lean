module

public import Idempotent_Ultrafilters.ArithmeticBaireProjection
public import Idempotent_Ultrafilters.ArithmeticBaireInput
public import Idempotent_Ultrafilters.LambdaArRows
public import Idempotent_Ultrafilters.ArithmeticScopeProof

/-! # Disjoint open codes from one fixed comprehension instance -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace Henkin.BaireScheme

open Chain

open PRCode PRCode.Vocabulary

theorem universal {rules : ArithmeticRules} {C : Chain rules} {p : Form Γ}
    (d : ∀ e, C.Holds e p) : C.Holds C.emptyAssignment (close p) := by
  induction Γ with
  | nil => exact d _
  | cons t _ ih => exact ih fun e => holds_all.mpr fun x => d (Assignment.cons x e)

variable {p : Form (N::R::Γ)}

theorem fixed_tests (a : Arithmetic p) :
    Bare [Tables.lambdaBase,projection] (close (statement p)) := by
  apply (allLogic .recursion).complete
  intro (D : Chain .recursion) e h
  have he : @e = @D.emptyAssignment := by funext t x; cases x
  subst e
  have b := (Tables.holds_lambdaBase D).mp (h _ (by simp))
  let w := Chain.basicLaws b
  exact universal fun g => fixed w g ((holds_projection w _).mp (h _ (by simp))) a

theorem fixed_recursion {V : Vocabulary} (k : V.WordOps) (a : Arithmetic p) :
    Bare [projection.expand V.expansion] ((close (statement p)).expand V.expansion) := by
  have d := (fixed_tests a).expand V.expansion
  simp only [List.map_cons,List.map_nil] at d
  exact discharge d (lambda_base k)

end Henkin.BaireScheme

end Idempotent_Ultrafilters.Higher.Lambda
