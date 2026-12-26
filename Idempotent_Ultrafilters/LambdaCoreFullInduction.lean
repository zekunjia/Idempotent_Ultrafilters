module

public import Idempotent_Ultrafilters.LambdaCoreComprehension
public import Idempotent_Ultrafilters.LambdaInduction

/-! # Induction on a numerical formula by comprehension of its zero test -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ : Ctx} {H : List (Form Γ)} {p : Form (N::Γ)}

theorem induction_from_CA {rules : ArithmeticRules} (d : Proof false H (CA p) rules) :
    Proof false H (inductionScheme p) rules := by
  apply Proof.obtain d
  rw [inductionScheme_wk]
  apply Proof.intro
  apply Proof.intro
  let a : Term (N::R::Γ) N := .app (.var (.succ .zero)) (.var .zero)
  exact induction_from_test (.eq a .zero) (Proof.add (Proof.add first)) (Proof.add first) first

namespace CoreSearch

theorem search_induction {m : Var Γ F} (hm : Search.searches m ∈ H)
    (hp : Numerical p) : Bare H (inductionScheme p) :=
  induction_from_CA (comprehension hm hp)

theorem free_induction {u : Var Γ F} (hu : Bare H (freeness u))
    (hp : Numerical p) : Bare H (inductionScheme p) :=
  induction_from_CA (free_comprehension hu hp)

end CoreSearch

end Idempotent_Ultrafilters.Higher.Lambda
