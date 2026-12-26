module

public import Idempotent_Ultrafilters.LambdaComprehension

/-! # Arithmetic comprehension as an internal consequence of freeness -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Arith

open Search

variable {Γ : Ctx} {H : List (Form Γ)}

theorem free_search {u : Var Γ F} (h : Proves H (free (.var u))) :
    Proves H (.ex F (searches .zero)) :=
  .mp (.intro (exists_search u (List.mem_cons_self ..))) (of_free h)

def insertAt (t : Ty) (p : Form (N::Γ)) : Form (N::t::Γ) :=
  p.subst (Subst.lift (fun v => .var (.succ v)))

def CA (p : Form (N::Γ)) : Form Γ :=
  .ex R (.all N ((Form.eq (.app (.var (.succ .zero)) (.var .zero)) .zero).iff (insertAt R p)))

theorem CA_intro {rules : ArithmeticRules} (p : Form (N::Γ)) (x : Term Γ R)
    (d : Proof false H (.all N ((Form.eq (x.wk.app (.var .zero)) .zero).iff p)) rules) :
    Proof false H (CA p) rules := by
  apply Proof.witness x
  have h : (insertAt R p).subst (Subst.lift (Subst.single x)) = p := by
    rw [insertAt,Form.subst_subst]
    apply Eq.trans _ p.subst_id
    congr 1
    funext _ v
    cases v <;> rfl
  change Proof false H (Form.all N ((Form.eq (x.wk.app (.var .zero)) .zero).iff
    ((insertAt R p).subst (Subst.lift (Subst.single x))))) rules
  rw [h]
  exact d

theorem search_implies_CA {m : Var Γ F} (hm : searches m ∈ H)
    (p : Form (N::Γ)) (hp : Numerical p) : Proves H (CA p) :=
  CA_intro p (realWith (.var m) p) (realWith_correct hm p hp)

theorem CA_wk (p : Form (N::Γ)) (t : Ty) : (CA p).wk (τ := t) = CA (insertAt t p) := by
  have e : (insertAt R p).subst
      (Subst.lift (Subst.lift (fun v => .var (.succ (τ := t) v)))) =
      insertAt R (insertAt t p) := by
    unfold insertAt
    rw [Form.subst_subst, Form.subst_subst]
    congr 1
    funext _ v
    cases v <;> rfl
  change Form.ex R (Form.all N ((Form.eq (.app (.var (.succ .zero)) (.var .zero)) .zero).iff
    ((insertAt R p).subst (Subst.lift (Subst.lift (fun v => .var (.succ (τ := t) v))))))) = _
  rw [e]
  rfl

theorem free_implies_CA {u : Var Γ F} (h : Proves H (free (.var u)))
    (p : Form (N::Γ)) (hp : Numerical p) : Proves H (CA p) := by
  apply Proof.obtain (free_search h)
  rw [CA_wk]
  exact search_implies_CA (m := .zero) (List.mem_cons_self ..) _ (hp.subst _)

theorem CA_iff (p : Form (N::Γ)) (e : ctx Γ) :
    (CA p).holds e ↔ ∃ x : R.den, ∀ n : ℕ, x n = 0 ↔ p.holds (e,n) := by
  apply exists_congr
  intro x
  apply forall_congr'
  intro n
  refine (Form.holds_iff (Γ := N::R::Γ) _ _ ((e,x),n)).trans (iff_congr Iff.rfl ?_)
  apply Form.holds_subst
  intro υ v
  cases v <;> rfl

end Idempotent_Ultrafilters.Higher.Lambda
