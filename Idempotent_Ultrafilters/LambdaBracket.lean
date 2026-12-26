module

public import Idempotent_Ultrafilters.LambdaRules
public import Idempotent_Ultrafilters.LambdaRecursiveExpand

/-!
# Typed bracket abstraction

A combinatory term has only applications, variables and a fixed collection
of constants. The constants are represented by closed terms of the typed
language. All equations below are derivations with empty hypotheses in
the restricted calculus. Bracket abstraction also preserves absence of
indexed arithmetic constants.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ : Ctx} {σ τ υ : Ty}
variable {rules : ArithmeticRules}

def Term.suc : Term Γ R := .lam (.succ (.var .zero))

def Term.recConst : Term Γ (N ⇒ₜ (N ⇒ₜ R) ⇒ₜ R) :=
  .lam (.lam (.lam (.recursor (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero))))

inductive Combinatory {Γ : Ctx} : {σ : Ty} → Term Γ σ → Prop where
  | var {σ : Ty} (v : Var Γ σ) : Combinatory (.var v)
  | K (σ τ : Ty) : Combinatory (.K σ τ)
  | S (σ τ υ : Ty) : Combinatory (.S σ τ υ)
  | zero : Combinatory .zero
  | suc : Combinatory .suc
  | prim {f : ℕ → ℕ} (h : Primrec f) : Combinatory (.prim h)
  | bin {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) : Combinatory (.bin h)
  | recConst : Combinatory .recConst
  | app {σ τ : Ty} {f : Term Γ (σ ⇒ₜ τ)} {x : Term Γ σ} :
      Combinatory f → Combinatory x → Combinatory (f.app x)

theorem Term.unindexed_rename {Δ : Ctx} (t : Term Γ σ) (ρ : Ren Γ Δ) :
    (t.rename ρ).Unindexed ↔ t.Unindexed := by
  induction t generalizing Δ with
  | var | zero | prim | bin => rfl
  | succ _ ih | lam _ ih => exact ih _
  | app _ _ ih jh => exact and_congr (ih _) (jh _)
  | recursor _ _ _ ih jh kh => exact and_congr (ih _) (and_congr (jh _) (kh _))

private theorem pair_app {f g : Term Γ (σ ⇒ₜ τ)} {x y : Term Γ σ}
    (d : Proof false [] (Equal (σ ⇒ₜ τ) f g) rules)
    (e : Proof false [] (Equal σ x y) rules) :
    Proof false [] (Equal τ (f.app x) (g.app y)) rules :=
  (d.fn x).extTrans (e.extArg g)

namespace Combinatory

private theorem s_unindexed : (Term.S (Γ := Γ) σ τ υ).Unindexed :=
  ⟨⟨trivial,trivial⟩,trivial,trivial⟩

/-- The bracket implements the body at the newest variable, without
introducing indexed symbols into a body that uses none. -/
def Bracket (b : Term (σ :: Γ) τ) (rules : ArithmeticRules := .indexed) : Prop :=
  ∃ f : Term Γ (σ ⇒ₜ τ), Combinatory f ∧
    Proof false [] (Equal τ (f.wk.app (.var .zero)) b) rules ∧
    (b.Unindexed → f.Unindexed)

theorem constant {a : Term Γ τ} (h : Combinatory a) : Bracket (a.wk (τ := σ)) rules :=
  ⟨(Term.K τ σ).app a,.app (.K _ _) h,.defining (.K a.wk (.var .zero)),
    fun e => ⟨trivial,(a.unindexed_rename Var.succ).mp e⟩⟩

theorem identity : Bracket (Γ := Γ) (σ := σ) (Term.var .zero) rules := by
  let f : Term Γ (σ ⇒ₜ (σ ⇒ₜ σ) ⇒ₜ σ) := .K σ (σ ⇒ₜ σ)
  let g : Term Γ (σ ⇒ₜ σ ⇒ₜ σ) := .K σ σ
  let x : Term (σ :: Γ) σ := .var .zero
  refine ⟨((Term.S σ (σ ⇒ₜ σ) σ).app f).app g,.app (.app (.S _ _ _) (.K _ _)) (.K _ _),?_,
    fun _ => ⟨⟨s_unindexed,trivial⟩,trivial⟩⟩
  have d : Proof false [] (Equal σ ((((Term.S σ (σ ⇒ₜ σ) σ).app f.wk).app g.wk).app x)
      ((f.wk.app x).app (g.wk.app x))) rules := .defining (.S _ _ _)
  exact d.extTrans (.defining (.K x (g.wk.app x)))

theorem bracket {b : Term (σ :: Γ) τ} (h : Combinatory b) : Bracket b rules := by
  induction h with
  | var v =>
    cases v with
    | zero => exact identity
    | succ w => exact constant (.var w)
  | K a b => exact constant (.K a b)
  | S a b c => exact constant (.S a b c)
  | zero => exact constant .zero
  | suc => exact constant .suc
  | recConst => exact constant .recConst
  | prim hp => exact constant (.prim hp)
  | bin hp => exact constant (.bin hp)
  | @app a b _ _ _ _ ih jh =>
    obtain ⟨f,hf,df,uf⟩ := ih
    obtain ⟨g,hg,dg,ug⟩ := jh
    refine ⟨((Term.S σ a b).app f).app g,.app (.app (.S _ _ _) hf) hg,?_,
      fun e => ⟨⟨s_unindexed,uf e.1⟩,ug e.2⟩⟩
    have d := pair_app df dg
    exact Proof.extTrans (.defining (.S f.wk g.wk (.var .zero))) d

end Combinatory

theorem Term.beta_newest (a : Term (σ :: Γ) τ)
    {L : List (Form (σ :: Γ))} :
    Proof false L (Equal τ (a.lam.wk.app (.var .zero)) a) rules := by
  let b := a.rename (Ren.lift (τ := σ) (fun v => Var.succ (τ := σ) v))
  have hb : b.inst (.var .zero) = a := by
    unfold b
    rw [inst,rename_subst]
    apply Eq.trans _ a.subst_id
    congr 1
    funext _ v
    cases v <;> rfl
  have d : Proof false L (Equal τ (a.lam.wk.app (.var .zero)) (b.inst (.var .zero))) rules :=
    .defining (.beta b (.var .zero))
  rwa [hb] at d

theorem Term.recConst_apply (a : Term Γ N)
    (f : Term Γ (N ⇒ₜ R)) (n : Term Γ N) :
    Proof false [] (Equal N (((recConst.app a).app f).app n) (.recursor a f n)) rules := by
  let u : Term (N :: Γ) ((N ⇒ₜ R) ⇒ₜ R) :=
    .lam (.lam (.recursor (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero)))
  let v : Term ((N ⇒ₜ R) :: Γ) R :=
    .lam (.recursor a.wk.wk (.var (.succ .zero)) (.var .zero))
  let w : Term (N :: Γ) N := .recursor a.wk f.wk (.var .zero)
  have du : Proof false [] (Equal ((N ⇒ₜ R) ⇒ₜ R) (recConst.app a) v.lam) rules :=
    .defining (.beta u a)
  have dv : Proof false [] (Equal R (v.lam.app f) (v.inst f)) rules := .defining (.beta v f)
  have hv : v.inst f = w.lam := by
    change (.lam (.recursor (a.wk.wk.subst (Subst.lift (Subst.single f))) f.wk
      (.var .zero)) : Term Γ R) = _
    rw [drop_middle]
  have dw : Proof false [] (Equal N (w.lam.app n) (w.inst n)) rules := .defining (.beta w n)
  have hw : w.inst n = .recursor a f n := by
    change Term.recursor (a.wk.inst n) (f.wk.inst n) n = _
    rw [drop_wk,drop_wk]
  rw [hv] at dv
  rw [hw] at dw
  exact (((du.fn f).extTrans dv).fn n).extTrans dw

theorem Term.combinatory_preserving (t : Term Γ σ) :
    ∃ t' : Term Γ σ, Combinatory t' ∧ Proof false [] (Equal σ t' t) rules ∧
      (t.Unindexed → t'.Unindexed) := by
  induction t with
  | var v => exact ⟨_,.var v,.refl _,id⟩
  | prim h => exact ⟨_,.prim h,.refl _,id⟩
  | bin h => exact ⟨_,.bin h,.refl _,id⟩
  | zero => exact ⟨_,.zero,.refl _,id⟩
  | app _ _ ih jh =>
    obtain ⟨_,hf,df,uf⟩ := ih
    obtain ⟨_,hx,dx,ux⟩ := jh
    exact ⟨_,.app hf hx,pair_app df dx,fun h => ⟨uf h.1,ux h.2⟩⟩
  | lam b ih =>
    obtain ⟨_,hb,db,ub⟩ := ih
    obtain ⟨f,hf,df,uf⟩ := hb.bracket (rules := rules)
    refine ⟨f,hf,?_,fun h => uf (ub h)⟩
    rw [Equal]
    exact .gen ((df.extTrans db).extTrans b.beta_newest.extSym)
  | succ n ih =>
    obtain ⟨_,hn,dn,un⟩ := ih
    have e : Proof false [] (Equal N (suc.app n) n.succ) rules :=
      .defining (.beta (.succ (.var .zero)) n)
    exact ⟨_,.app .suc hn,(dn.extArg suc).extTrans e,fun h => ⟨trivial,un h⟩⟩
  | recursor a f n ih jh kh =>
    obtain ⟨_,ha,da,ua⟩ := ih
    obtain ⟨_,hf,df,uf⟩ := jh
    obtain ⟨_,hn,dn,un⟩ := kh
    have e := pair_app (pair_app (da.extArg recConst) df) dn
    exact ⟨_,.app (.app (.app .recConst ha) hf) hn,e.extTrans (recConst_apply a f n),
      fun h => ⟨⟨⟨⟨trivial,trivial,trivial⟩,ua h.1⟩,uf h.2.1⟩,un h.2.2⟩⟩

theorem Term.combinatory (t : Term Γ σ) :
    ∃ t' : Term Γ σ, Combinatory t' ∧ Proof false [] (Equal σ t' t) rules := by
  obtain ⟨u,h,d,_⟩ := t.combinatory_preserving (rules := rules)
  exact ⟨u,h,d⟩

/-- Expansion followed by bracket abstraction uses no indexed constants
and requires only the defining equations of the term constructors. -/
theorem Term.expand_combinatory (L : Expansion) (t : Term Γ σ) :
    ∃ t' : Term Γ σ, Combinatory t' ∧ t'.Unindexed ∧ Bare [] (Equal σ t' (t.expand L)) := by
  obtain ⟨u,h,d,e⟩ := (t.expand L).combinatory_preserving (rules := .recursion)
  exact ⟨u,h,e (t.expand_unindexed L),d⟩

end Idempotent_Ultrafilters.Higher.Lambda
