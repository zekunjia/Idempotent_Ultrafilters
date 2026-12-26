module

public import Idempotent_Ultrafilters.FcIntoLambdaSyntax

/-!
# Compatibility with binding and simultaneous substitution

Agreement on the images of source variables suffices. No inverse to the
type embedding, nor any extension of substitutions to unrelated types,
is used.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.IntoLambda

open Degree Ty

variable {Γ Δ : Ctx} {t u : Ty}
variable {ρ : Sub Γ Δ} {θ : Lambda.Subst (context Γ) (context Δ)}

def Agrees (ρ : Sub Γ Δ) (θ : Lambda.Subst (context Γ) (context Δ)) :=
  ∀ {t} (v : Var Γ t), term (ρ v) = θ (variableOf v)

theorem term_subst (a : Term Γ t) (h : Agrees ρ θ) :
    term (a.subst ρ) = (term a).subst θ := by
  induction a with
  | var v => exact h v
  | num n =>
    change numeral n = (numeral n).subst θ
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Lambda.Term.succ ih
  | prim k f g =>
    change Lambda.Term.inject (context Δ) (symbol k f g) =
      (Lambda.Term.inject (context Γ) (symbol k f g)).subst θ
    rw [← Lambda.Term.subst_id (Lambda.Term.inject (context Δ) _),
      Lambda.Term.inject,Lambda.Term.inject,Lambda.Term.rename_subst,Lambda.Term.rename_subst]
    congr 1
    funext _ v
    nomatch v
  | recursor | S => rfl
  | K r s => cases r <;> cases s <;> rfl
  | app n t _ _ ih jh =>
    rw [Term.subst,term,term,ih,jh]
    cases n <;> cases t <;> rfl

theorem term_wk (a : Term Γ t) :
    term (a.wk (u := u)) = (term a).wk (τ := embed u) := by
  rw [Lambda.Term.wk_eq_subst]
  exact term_subst a (fun _ => rfl)

theorem Agrees.lift (h : Agrees ρ θ) :
    Agrees (Fc.lift (t := u) ρ) (Lambda.Subst.lift θ) := by
  intro s v
  cases v with
  | here => rfl
  | there v =>
    change term ((ρ v).wk (u := u)) = (θ (variableOf v)).wk
    rw [term_wk,h v]

theorem formula_subst (p : Form Γ) (h : Agrees ρ θ) :
    formula (p.subst ρ) = (formula p).subst θ := by
  induction p generalizing Δ with
  | eq a b =>
    rw [Form.subst,formula,formula,Lambda.Equal.subst,term_subst a h,term_subst b h]
  | bot => rfl
  | imp _ _ ih jh | and _ _ ih jh =>
    rw [Form.subst,formula,formula,Lambda.Form.subst,ih h,jh h]
  | all _ _ ih | ex _ _ ih =>
    rw [Form.subst,formula,formula,Lambda.Form.subst,ih h.lift]

theorem formula_wk (p : Form Γ) :
    formula (p.wk (u := u)) = (formula p).wk (τ := embed u) :=
  formula_subst p (fun _ => rfl)

theorem formula_up (H : List (Form Γ)) (u : Ty) :
    (up H u).map formula = Lambda.up (H.map formula) (embed u) := by
  simp only [up,Lambda.up,List.map_map,Function.comp_def,formula_wk]

theorem formula_inst (p : Form (t::Γ)) (a : Term Γ t) :
    formula (p.inst a) = (formula p).inst (term a) := by
  apply formula_subst (ρ := plug a) (θ := Lambda.Subst.single (term a))
  intro s v
  cases v <;> rfl

theorem formula_choice (p : Form (N::R::Γ)) :
    formula (choice 1 p) = Lambda.choice Lambda.R (formula p) := by
  have e : Agrees (choose (Γ := Γ) 1) (Lambda.choose Lambda.R) := by
    intro s v
    match v with
    | .here | .there .here => rfl
    | .there (.there _) => cases s <;> rfl
  rw [choice,formula,formula,formula,formula,formula,formula_subst p e]
  rfl

end Idempotent_Ultrafilters.Higher.Fc.IntoLambda
