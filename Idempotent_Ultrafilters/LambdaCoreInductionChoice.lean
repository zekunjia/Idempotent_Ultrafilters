module

public import Idempotent_Ultrafilters.LambdaCoreInductionBase

/-! # Choosing numerical outputs uniformly in a numerical argument -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.CoreSearch

variable {Γ Δ : Ctx}

namespace Induction

/-- Lift a numerical input to the value of a real at zero. -/
def viaZero (p : Form (N::N::Γ)) : Form (N::R::Γ) :=
  p.subst (Subst.lift (push (headVar.app .zero) (shift Term.var)))

theorem viaZero_at (p : Form (N::N::Γ)) (ρ : Subst Γ Δ) (x : Term Δ R) (y : Term Δ N) :
    point (viaZero p) ρ x y = point p ρ (x.app .zero) y := by
  rw [point,viaZero,Form.subst_subst,point]
  congr 1
  funext _ v
  match v with
  | .zero | .succ .zero | .succ (.succ _) => rfl

private def constant (x : Term Δ N) : Term Δ R := .lam x.wk

private def restrict (u : Term Δ F) : Term Δ R :=
  .lam (u.wk.app (constant headVar))

private theorem restrict_wk (u : Term Δ F) :
    (restrict u).wk (τ := N) = restrict u.wk := by
  rw [Term.wk_eq_subst, restrict, restrict, Term.subst, Term.subst, Term.wk_subst,
    ← Term.wk_eq_subst]
  rfl

private theorem restrict_at (u : Term Δ F) (x : Term Δ N) {H : List (Form Δ)} :
    Bare H (.eq ((restrict u).app x) (u.app (constant x))) := by
  have e : Bare H (.eq ((restrict u).app x) ((u.wk.inst x).app (constant x))) :=
    .defining (.beta (u.wk.app (constant headVar)) x)
  rwa [Term.drop_wk] at e

theorem restrict_selects {p : Form (N::N::Γ)} {ρ : Subst Γ Δ} {u : Term Δ F}
    {H : List (Form Δ)} (h : Bare H (selects (viaZero p) ρ u)) :
    Bare H ((Form.ex R (.all N (p.subst (choose N)))).subst ρ) := by
  apply ex_at (restrict u)
  apply select_intro
  have a := h.wk N
  rw [shift_selects] at a
  let i : Term (N::Δ) N := headVar
  have b := select_at a (constant i)
  rw [viaZero_at] at b
  have e : Bare (up H N) (Equal N ((constant i).app .zero) i) :=
    .defining (.beta i.wk .zero)
  rw [restrict_wk]
  exact change_output (restrict_at u.wk i).sym (change_input e b)

end Induction

open Induction

/-- Number-to-number choice follows from choice on reals by evaluation at
zero and restriction to constant reals. No assumptions on the types of
parameters in the quantifier-free matrix are needed. -/
theorem scalar_choice {p : Form (N::N::Γ)} (q : QF p) : Bare [] (choice N p) := by
  apply Proof.intro
  have t : QF (viaZero p) := q.subst _
  have total : Bare [.all N (.ex N p)] (.all R (.ex N (viaZero p))) := by
    apply Proof.gen
    let x : Term (R::Γ) R := headVar
    exact all_at (q := .ex N p) (ρ := shift Term.var) first (x.app .zero)
  have s := Proof.mp (.ac (viaZero p) t.numerical (.inr ⟨rfl,t⟩)) total
  apply Proof.obtain s
  apply restrict_selects (ρ := shift Term.var) (u := headVar)
  rw [selects,push_id,Form.subst_id]
  exact first

end Idempotent_Ultrafilters.Higher.Lambda.CoreSearch
