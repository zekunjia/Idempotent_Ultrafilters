module

public import Idempotent_Ultrafilters.LambdaStrictSyntax

/-! # Congruence of the three-sort terms in the recursion calculus

A substitution need respect equality only on the three sorts. Lifting
this relation under abstraction gives a direct induction on conversions;
no condition is imposed on variables of unused types in the context.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict.Conv

variable {Γ Δ : Ctx} {σ τ : Ty}

private abbrev DerEq (x y : Term Γ σ) := Proof false [] (Equal σ x y) .recursion

private def Matches (r t : Subst Γ Δ) :=
  ∀ {τ} (v : Var Γ τ), Small τ → DerEq (r v) (t v)

private theorem Matches.lift {r t : Subst Γ Δ} (h : Matches r t) :
    Matches (Subst.lift (τ := σ) r) (Subst.lift t) := by
  intro τ v s
  cases v with
  | zero => exact .refl _
  | succ v =>
    have e := (h v s).subst (fun w => Term.var (Var.succ (τ := σ) w))
    rw [Equal.subst,← Term.wk_eq_subst,← Term.wk_eq_subst] at e
    exact e

private theorem eqApp {f g : Term Γ (σ ⇒ₜ τ)} {x y : Term Γ σ}
    (d : DerEq f g) (e : DerEq x y) : DerEq (f.app x) (g.app y) :=
  (d.fn x).extTrans (e.extArg g)

private theorem eqLam {a b : Term (σ :: Γ) τ} (e : DerEq a b) : DerEq a.lam b.lam := by
  unfold DerEq
  rw [Equal]
  exact .gen ((a.beta_newest.extTrans e).extTrans b.beta_newest.extSym)

private theorem eqSucc {a b : Term Γ N} (e : DerEq a b) : DerEq a.succ b.succ := by
  have β (t : Term Γ N) : DerEq (Term.suc.app t) t.succ :=
    .defining (.beta (.succ (.var .zero)) t)
  exact ((β a).extSym.extTrans (e.extArg Term.suc)).extTrans (β b)

private theorem eqRec {a b i j : Term Γ N} {u v : Term (N :: N :: Γ) N}
    (d : DerEq a b) (e : DerEq u v) (t : DerEq i j) : DerEq (loop a u i) (loop b v j) := by
  have s := eqApp (eqApp (d.extArg Term.recConst) (eqLam (eqLam e))) t
  exact ((Term.recConst_apply a u.lam.lam i).extSym.extTrans s).extTrans
    (Term.recConst_apply b v.lam.lam j)

private theorem step_eq (a : Term Γ N) (b : Term (N :: N :: Γ) N) (i : Term Γ N) :
    DerEq (loop a b i.succ) ((b.inst (loop a b i).wk).inst i) := by
  let x := loop a b i
  have r : DerEq (loop a b i.succ) ((b.lam.lam.app i).app x) :=
    .defining (.recStep a b.lam.lam i)
  have d : DerEq (b.lam.lam.app i) (b.lam.inst i) := .defining (.beta b.lam i)
  have f := r.extTrans (d.fn x)
  rw [Term.lam_inst] at f
  have e : (b.inst x.wk).inst i = (b.subst (Subst.lift (Subst.single i))).inst x := by
    rw [Term.inst, Term.inst_subst, show x.wk.subst (Subst.single i) = x from x.drop_wk i]
  rw [show (b.inst (loop a b i).wk).inst i = _ from e]
  exact f.extTrans (.defining (.beta _ x))

private theorem related {x y : Term Γ σ} (a : Conv x y) {r t : Subst Γ Δ}
    (h : Matches r t) : DerEq (x.subst r) (y.subst t) := by
  induction a generalizing Δ with
  | var s v => exact h v s
  | zero => exact .refl _
  | succ _ ih => exact eqSucc (ih h)
  | app _ _ _ ih jh => exact eqApp (ih h) (jh h)
  | lam _ _ ih => exact eqLam (ih h.lift)
  | recur _ _ _ ih jh kh => exact eqRec (ih h) (jh (Matches.lift h.lift)) (kh h)
  | @beta _ _ _ b x _ _ ih jh =>
    exact (eqApp (eqLam (ih h.lift)) (jh h)).extTrans
      (.defining ((Equation.beta (rules := .recursion) b x).subst t))
  | @eta _ _ _ f _ ih =>
    exact Proof.extTrans (.defining ((Equation.eta (rules := .recursion) f).subst r)) (ih h)
  | @start _ a b _ _ ih _ =>
    exact Proof.extTrans (.defining ((Equation.recZero (rules := .recursion) a b.lam.lam).subst r))
      (ih h)
  | @step _ a i b _ _ _ ih jh kh =>
    have e := (step_eq a b i).subst t
    rw [Equal.subst] at e
    exact (eqRec (ih h) (jh (Matches.lift h.lift)) (eqSucc (kh h))).extTrans e
  | symm _ ih =>
    have m : Matches t r := fun v s => (h v s).extSym
    exact (ih m).extSym
  | trans _ _ ih jh =>
    have m : Matches t t := fun _ _ => .refl _
    exact (ih h).extTrans (jh m)
  | subst _ _ ih jh =>
    rw [Term.subst_subst,Term.subst_subst]
    exact ih (fun v s => jh v s h)

theorem proof {x y : Term Γ σ} (h : Conv x y) : Proof false [] (Equal σ x y) .recursion := by
  have m : Matches (Γ := Γ) Term.var Term.var := fun _ _ => .refl _
  simpa only [Term.subst_id] using related h m

end Idempotent_Ultrafilters.Higher.Lambda.Strict.Conv
