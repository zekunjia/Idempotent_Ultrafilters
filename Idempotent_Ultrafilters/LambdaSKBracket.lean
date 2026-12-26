module

public import Idempotent_Ultrafilters.LambdaSKSyntax

/-! # Abstraction and interpretation of unindexed combinatory equations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.SK

variable {Γ Δ : Ctx} {σ τ : Ty}

def HasBracket (b : Term (σ :: Γ) τ) : Prop :=
  ∃ f : Term Γ (σ ⇒ₜ τ), Fit f ∧ Conv (f.wk.app (.var .zero)) b

private theorem constant {a : Term Γ τ} (h : Fit a) :
    HasBracket (a.wk (τ := σ)) :=
  ⟨(Term.K τ σ).app a,.app (.K _ _) h,.K h.wk (.var _)⟩

private theorem identity : HasBracket (Term.var (Γ := σ :: Γ) (σ := σ) .zero) := by
  let f : Term Γ (σ ⇒ₜ (σ ⇒ₜ σ) ⇒ₜ σ) := .K σ (σ ⇒ₜ σ)
  let g : Term Γ (σ ⇒ₜ σ ⇒ₜ σ) := .K σ σ
  let x : Term (σ :: Γ) σ := .var .zero
  have hf : Fit f := .K _ _
  have hg : Fit g := .K _ _
  have hx : Fit x := .var _
  exact ⟨((Term.S σ (σ ⇒ₜ σ) σ).app f).app g,.app (.app (.S _ _ _) hf) hg,
    (Conv.S hf.wk hg.wk hx).trans (.K hx (hg.wk.app hx))⟩

theorem exists_bracket {b : Term (σ :: Γ) τ} (h : Fit b) : HasBracket b := by
  obtain ⟨h,hu⟩ := h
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
  | prim | bin => exact False.elim hu
  | @app a b _ _ _ _ ih jh =>
    obtain ⟨f,hf,df⟩ := ih hu.1
    obtain ⟨g,hg,dg⟩ := jh hu.2
    exact ⟨((Term.S σ a b).app f).app g,.app (.app (.S _ _ _) hf) hg,
      (Conv.S hf.wk hg.wk (.var .zero)).trans (df.app dg)⟩

noncomputable def bracket (b : Term (σ :: Γ) τ) (h : Fit b) : Term Γ (σ ⇒ₜ τ) :=
  (exists_bracket h).choose

theorem bracket_fit (b : Term (σ :: Γ) τ) (h : Fit b) : Fit (bracket b h) :=
  (exists_bracket h).choose_spec.1

theorem bracket_eq (b : Term (σ :: Γ) τ) (h : Fit b) :
    Conv ((bracket b h).wk.app (.var .zero)) b :=
  (exists_bracket h).choose_spec.2

private theorem substitute {x : Term Γ σ} (hx : Combinatory x) {r t : Subst Γ Δ}
    (h : ∀ {τ} (v : Var Γ τ), Bare [] (Equal τ (r v) (t v))) :
    Bare [] (Equal σ (x.subst r) (x.subst t)) := by
  induction hx with
  | var v => exact h v
  | K | S | zero | suc | recConst | prim | bin => exact .refl _
  | @app _ _ f a _ _ ih jh => exact (ih.fn (a.subst r)).extTrans (jh.extArg (f.subst t))

/-- Interpretation uses only defining equations and the logical rules. -/
theorem Conv.proof {x y : Term Γ σ} (h : Conv x y) : Bare [] (Equal σ x y) := by
  induction h with
  | refl _ => exact .refl _
  | @app _ _ _ _ g a _ _ _ ih jh => exact (ih.fn a).extTrans (jh.extArg g)
  | K => exact .defining (.K _ _)
  | S => exact .defining (.S _ _ _)
  | @recZero _ a f _ _ =>
    exact (Term.recConst_apply a f .zero).extTrans (.defining (.recZero a f))
  | @recStep _ a i f _ _ _ =>
    have b : Bare [] (Equal N (Term.suc.app i) i.succ) :=
      .defining (.beta (.succ (.var .zero)) i)
    have d := (b.extArg ((Term.recConst.app a).app f)).extTrans (Term.recConst_apply a f i.succ)
    have e := d.extTrans (.defining (.recStep a f i))
    exact e.extTrans ((Term.recConst_apply a f i).extSym.extArg (f.app i))
  | ext _ _ _ ih =>
    unfold Bare
    rw [Equal]
    exact .gen ih
  | symm _ ih => exact ih.extSym
  | trans _ _ ih jh => exact ih.extTrans jh
  | @subst _ _ _ _ _ e r t _ ih jh =>
    have d := ih.subst r
    rw [Equal.subst] at d
    exact d.extTrans (substitute e.right.1 jh)

end Idempotent_Ultrafilters.Higher.Lambda.SK
