module

public import Idempotent_Ultrafilters.LambdaCoreInductionChoice
public import Idempotent_Ultrafilters.LambdaLogic

/-!
# Uniform propagation of numerical witnesses

The input real supplies the current index at zero and its witness at one.
A transition is required only when that witness is correct.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.CoreSearch.Induction

open Search

variable {Γ Δ : Ctx} {H : List (Form Δ)} {p : Form (N::N::Γ)} {ρ : Subst Γ Δ}

def progression (p : Form (N::N::Γ)) : Form Γ :=
  .all N (.imp (.ex N p) ((Form.ex N p).subst advance))

def transition (p : Form (N::N::Γ)) : Form (N::R::Γ) :=
  .imp (point p (shift Term.var) (headVar.app .zero) (headVar.app one)).wk
    (p.subst (Subst.lift (push (headVar.app .zero).succ (shift Term.var))))

theorem transition_qf (q : QF p) : QF (transition p) :=
  .imp ((q.subst _).subst _) (q.subst _)

theorem transition_point (p : Form (N::N::Γ)) (ρ : Subst Γ Δ) (x : Term Δ R)
    (y : Term Δ N) :
    point (transition p) ρ x y =
      .imp (point p ρ (x.app .zero) (x.app one)) (point p ρ (x.app .zero).succ y) := by
  rw [point,transition,Form.subst,wk_push,point_subst,Form.subst_subst]
  congr 1
  rw [point]
  congr 1
  funext _ v
  match v with
  | .zero | .succ .zero | .succ (.succ _) => rfl

private theorem exists_imp {a : Form Δ} {b : Form (N::Δ)}
    (d : Bare (a::H) (.ex N b)) : Bare H (.ex N (.imp a.wk b)) := by
  apply Lambda.split a
  · apply Proof.obtain d
    change Bare (b::up (a::H) N)
      (.ex N ((Form.imp a.wk b).subst (Subst.lift (fun v => .var (Var.succ (τ := N) v)))))
    apply Proof.witness (.var .zero)
    rw [Form.inst_up]
    exact .intro (Proof.add first)
  · apply Proof.witness .zero
    change Bare _ (.imp (a.wk.inst .zero) (b.inst .zero))
    rw [Form.drop_wk]
    exact .intro (explode (.mp (Proof.add first) first))

theorem step_at (d : Bare H ((progression p).subst ρ)) (i : Term Δ N) :
    Bare H (.imp (row p ρ i) (row p ρ i.succ)) := by
  have t := all_at d i
  rw [Form.subst,advance_push] at t
  exact t

theorem get_transition {H : List (Form Γ)} (q : QF p) (hs : Bare H (progression p)) :
    Bare H (.ex F (.all R ((transition p).subst (choose R)))) := by
  have t := transition_qf q
  refine .mp (.ac (transition p) t.numerical (.inr ⟨rfl,t⟩)) (.gen ?_)
  let x : Term (R::Γ) R := headVar
  let ρ : Subst Γ (R::Γ) := shift Term.var
  have d := step_at (ρ := ρ) (p := p) (hs.wk R) (x.app .zero)
  apply exists_imp
  exact .mp d.add (produce (y := x.app one) first)

theorem step_selected {u : Term Δ F} (d : Bare H (selects (transition p) ρ u))
    {i y : Term Δ N} (a : Bare H (point p ρ i y)) :
    Bare H (point p ρ i.succ (u.app (pairInput i y))) := by
  let x := pairInput i y
  have e := select_at d x
  rw [transition_point] at e
  have l : Bare H (.eq (x.app .zero) i) :=
    (pair_eval i y .zero).trans (.defining (.recZero _ _))
  have r : Bare H (.eq (x.app one) y) :=
    (pair_eval i y one).trans (hold_step i y .zero)
  have b := e.mp (change_output r.sym (change_input (σ := N) l.sym a))
  have t := Proof.replace (point p (shift ρ) headVar.succ (u.app x).wk) l
  rw [point_inst,point_inst,Term.drop_wk,Term.drop_wk] at t
  exact t b

end Idempotent_Ultrafilters.Higher.Lambda.CoreSearch.Induction
