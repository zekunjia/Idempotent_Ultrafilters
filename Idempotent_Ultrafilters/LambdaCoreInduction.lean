module

public import Idempotent_Ultrafilters.LambdaCoreInductionStep
public import Idempotent_Ultrafilters.LambdaInduction

/-!
# Existential induction using only the recursion equations

A single numerical recursion computes witnesses by following a chosen
transition. The induction invariant is the original quantifier-free matrix
applied to the index and this recursive term.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.CoreSearch

variable {Γ Δ : Ctx} {H : List (Form Δ)} {p : Form (N::N::Γ)} {ρ : Subst Γ Δ}

namespace Induction

def update (u : Term Δ F) : Term Δ (N ⇒ₜ R) :=
  .lam (.lam (u.wk.wk.app (pairInput (.var (.succ .zero)) (.var .zero))))

theorem update_wk (u : Term Δ F) : (update u).wk (τ := N) = update u.wk := by
  rw [Term.wk_eq_subst,update,update,Term.subst,Term.subst,Term.subst,Term.wk_subst,
    Term.wk_subst,← Term.wk_eq_subst]
  rfl

private theorem pair_subst (a b : Term Γ N) (ρ : Subst Γ Δ) :
    (pairInput a b).subst ρ = pairInput (a.subst ρ) (b.subst ρ) := by
  simp only [pairInput,Term.subst,Search.hold,Term.wk_subst,Subst.lift]
  rfl

theorem update_at (u : Term Δ F) (i y : Term Δ N) :
    Bare H (.eq (((update u).app i).app y) (u.app (pairInput i y))) := by
  let s : Term (N::N::Δ) N := u.wk.wk.app (pairInput (.var (.succ .zero)) (.var .zero))
  have a : Bare H (Equal R ((update u).app i) (s.lam.inst i)) :=
    .defining (.beta s.lam i)
  rw [Term.lam_inst] at a
  have b : Bare H (.eq (((update u).app i).app y)
      ((s.subst (Subst.lift (Subst.single i))).inst y)) :=
    (a.fn y).trans (.defining (.beta (s.subst (Subst.lift (Subst.single i))) y))
  unfold s at b
  rw [Term.subst,Term.drop_middle,pair_subst,Term.app_inst,Term.drop_wk] at b
  change Bare H (.eq _ (u.app ((pairInput i.wk headVar).subst (Subst.single y)))) at b
  rw [pair_subst,show i.wk.subst (Subst.single y) = i from i.drop_wk y] at b
  exact b

def follow (p : Form (N::N::Γ)) (ρ : Subst Γ Δ) (a : Term Δ N) (s : Term Δ (N ⇒ₜ R)) :=
  point p (shift ρ) headVar (.recursor a.wk s.wk headVar)

theorem follow_at (p : Form (N::N::Γ)) (ρ : Subst Γ Δ) (a : Term Δ N)
    (s : Term Δ (N ⇒ₜ R)) (i : Term Δ N) :
    (follow p ρ a s).inst i = point p ρ i (.recursor a s i) := by
  rw [follow,point_inst]
  change point p ρ i (.recursor (a.wk.inst i) (s.wk.inst i) i) = _
  rw [Term.drop_wk,Term.drop_wk]

private theorem wk_advance {σ : Ty} (x : Term Δ σ) : x.wk.subst advance = x.wk := by
  rw [Term.wk_eq_subst,Term.subst_subst]
  rfl

theorem follow_next (p : Form (N::N::Γ)) (ρ : Subst Γ Δ) (a : Term Δ N)
    (s : Term Δ (N ⇒ₜ R)) :
    (follow p ρ a s).subst advance =
      point p (shift ρ) headVar.succ (.recursor a.wk s.wk headVar.succ) := by
  rw [follow,point_subst,Term.subst,wk_advance,wk_advance]
  congr 1
  funext _ v
  exact wk_advance (ρ v)

theorem all_rows {u : Term Δ F} {a : Term Δ N} (q : QF p)
    (d : Bare H (selects (transition p) ρ u)) (base : Bare H (point p ρ .zero a)) :
    Bare H ((Form.all N (.ex N p)).subst ρ) := by
  have r : Bare H (.all N (follow p ρ a (update u))) := by
    apply Proof.induction (follow p ρ a (update u)) (.inr (q.subst _))
    · rw [follow_at]
      exact change_output (Proof.sym (.defining (.recZero _ _))) base
    · rw [follow_next,update_wk]
      have g := d.wk N
      rw [shift_selects] at g
      let y : Term (N::Δ) N := .recursor a.wk (update u.wk) headVar
      have ih : Bare (follow p ρ a (update u)::up H N) (point p (shift ρ) headVar y) := by
        unfold follow
        rw [update_wk]
        exact first
      have step := step_selected g.add ih
      exact change_output
        (Proof.sym (Proof.trans (.defining (.recStep _ _ _)) (update_at _ _ y))) step
  apply Proof.gen
  have s := (r.wk N).spec (.var .zero)
  rw [Form.inst_up] at s
  have a' := produce s
  rw [row,push_lift] at a'
  exact a'

theorem with_start {u : Term Δ F} (q : QF p)
    (d : Bare H (selects (transition p) ρ u)) (z : Bare H (row p ρ .zero)) :
    Bare H ((Form.all N (.ex N p)).subst ρ) := by
  apply Proof.obtain z
  rw [Form.subst_wk]
  have g := d.wk N
  rw [shift_selects] at g
  apply all_rows (a := headVar) q g.add
  have e : @Eq (Subst (N::N::Γ) (N::Δ)) (push headVar (push .zero (shift ρ)))
      (Subst.lift (push .zero ρ)) := by
    funext _ v
    match v with
    | .zero | .succ .zero | .succ (.succ _) => rfl
  rw [point,e]
  exact first

end Induction

open Induction

/-- Induction for a single existential numerical witness over a
quantifier-free matrix with arbitrary finite-type parameters. -/
theorem sigma_induction (q : QF p) : Bare [] (inductionScheme (.ex N p)) := by
  apply Proof.intro
  apply Proof.intro
  apply Proof.obtain (get_transition q first)
  apply with_start (ρ := shift Term.var) (u := headVar) q
  · rw [selects,push_id,Form.subst_id]
    exact first
  · have z : Bare [(Form.ex N p).inst .zero] ((Form.ex N p).inst .zero) := first
    have a := z.wk F
    rw [Form.inst_wk,inst_push] at a
    exact a.add.add

end Idempotent_Ultrafilters.Higher.Lambda.CoreSearch
