module

public import Idempotent_Ultrafilters.FcIntoLambdaSubst
public import Idempotent_Ultrafilters.FcIntoLambdaEquations
public import Idempotent_Ultrafilters.LambdaCoreInduction
public import Idempotent_Ultrafilters.LambdaSearchLimit

/-!
# Derivability from the elementary degree-two calculus

The target permits only the recursion equations, quantifier-free induction
and quantifier-free choice from reals to numbers. The existential induction
case is interpreted by the derived witness-propagation scheme.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.IntoLambda

open Degree Ty

variable {Γ : Ctx} {H : List (Form Γ)} {p : Form Γ}

private theorem extensionality {n : ℕ} {t : Ty} {f g : Term Γ (arr n t)}
    (d : Lambda.Bare (H.map formula) (formula (.all (low n) (.eq
      (.app n t f.wk (.var .here)) (.app n t g.wk (.var .here)))))) :
    Lambda.Bare (H.map formula) (formula (.eq f g)) := by
  simp only [formula,term,term_wk] at d
  cases n <;> cases t <;> exact d

private theorem progress {q : Form (N::Γ)}
    {L : List (Lambda.Form (context (N::Γ)))}
    (d : Lambda.Bare L (formula (q.subst advance))) :
    Lambda.Bare L ((formula q).subst Lambda.advance) := by
  let i : Term (N::Γ) N := .var .here
  let r := Lambda.insertAt Lambda.N (formula q)
  have e : formula (q.subst advance) = r.inst (term i.succ) := by
    unfold r Lambda.insertAt
    erw [Lambda.CoreSearch.Induction.inst_push]
    apply formula_subst
    intro t v
    cases v <;> rfl
  rw [e] at d
  have a := Lambda.Proof.replace r (succ_eq i) d
  erw [← Lambda.Form.inst_next]
  exact a

private theorem step {q : Form (N::Γ)} (h : Inductible q)
    (z : Lambda.Bare (H.map formula) (formula (q.inst (.num 0))))
    (s : Lambda.Bare ((q::up H N).map formula) (formula (q.subst advance))) :
    Lambda.Bare (H.map formula) (formula (.all N q)) := by
  have scheme : Lambda.Bare [] (Lambda.inductionScheme (formula q)) := by
    cases h with
    | matrix a => exact Lambda.inductible_scheme (qf a)
    | sigma a => exact Lambda.CoreSearch.sigma_induction (qf a)
  rw [formula_inst] at z
  rw [List.map_cons,formula_up] at s
  exact .mp (.mp (scheme.mono (List.nil_subset _)) z) (.gen (.intro (progress s)))

private theorem transport {rules : ArithmeticRules} (d : Proof false H p rules)
    (r : rules = .elementary) : Lambda.Bare (H.map formula) (formula p) := by
  induction d with
  | hyp h => exact .hyp (List.mem_map_of_mem h)
  | intro _ ih => exact .intro (ih r)
  | mp _ _ ih jh => exact .mp (ih r) (jh r)
  | classical _ ih => exact .classical (ih r)
  | conj _ _ ih jh => exact .conj (ih r) (jh r)
  | left _ ih => exact .left (ih r)
  | right _ ih => exact .right (ih r)
  | gen _ ih =>
    have a := ih r
    rw [formula_up] at a
    exact .gen a
  | spec x _ ih =>
    rw [formula_inst]
    exact .spec (term x) (ih r)
  | witness x _ ih =>
    have a := ih r
    rw [formula_inst] at a
    exact .witness (term x) a
  | obtain _ _ ih jh =>
    have a := jh r
    rw [List.map_cons,formula_up,formula_wk] at a
    exact .obtain (ih r) a
  | refl x => exact .refl (term x)
  | replace q _ _ ih jh =>
    have a := jh r
    rw [formula_inst] at a ⊢
    exact .replace (formula q) (ih r) a
  | ext _ ih => exact extensionality (ih r)
  | defining e => exact (equation (r ▸ e)).mono (List.nil_subset _)
  | nonzero x =>
    exact .intro (.mp (.nonzero (term x)) ((succ_eq x).sym.trans Lambda.first))
  | injective x y =>
    exact .intro (.mp (.injective (term x) (term y))
      ((succ_eq x).sym.trans (Lambda.Proof.trans Lambda.first (succ_eq y))))
  | induction q h _ _ ih jh =>
    exact step (h.resolve_left (by decide)) (ih r) (jh r)
  | ac q h =>
    have a := qf (h.resolve_left (by decide))
    rw [formula_choice]
    exact .ac (formula q) a.numerical (.inr ⟨rfl,a⟩)

/-- Every elementary derivation translates, including those with arbitrary
open hypotheses and higher-type equality. -/
theorem proof (d : BasicProof H p) :
    Lambda.Bare (H.map formula) (formula p) :=
  transport d rfl

end Idempotent_Ultrafilters.Higher.Fc.IntoLambda
