module

public import Idempotent_Ultrafilters.LambdaSKUnder
public import Idempotent_Ultrafilters.LambdaSKBracket

/-! # Compiling a term into typed combinators -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.SK

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

/-- Compilation uses only zero, successor, numerical recursion, K and S.
The indexed operations have no equations in the source fragment. -/
noncomputable def build : {Γ : Ctx} → {σ : Ty} → Term Γ σ → {t : Term Γ σ // Fit t}
  | _, _, .var v => ⟨_,.var v⟩
  | _, _, .zero => ⟨_,.zero⟩
  | _, _, .succ x => ⟨_,Fit.suc.app (build x).property⟩
  | _, _, .app f x => ⟨_,Fit.app (build f).property (build x).property⟩
  | _, _, .lam b => ⟨_,bracket_fit (build b).val (build b).property⟩
  | _, _, .recursor a f n => ⟨_,Fit.app (Fit.app (Fit.app Fit.recConst
      (build a).property) (build f).property) (build n).property⟩
  | _, _, .prim _ => ⟨_,(Fit.K N N).app .zero⟩
  | _, _, .bin _ => ⟨_,(Fit.K R N).app ((Fit.K N N).app .zero)⟩

noncomputable def code (x : Term Γ σ) : Term Γ σ := (build x).val

theorem code_fit (x : Term Γ σ) : Fit (code x) := (build x).property

theorem code_lam (b : Term (σ::Γ) τ) :
    Conv ((code b.lam).wk.app (.var .zero)) (code b) :=
  bracket_eq (code b) (code_fit b)

theorem code_app (f : Term Γ (σ ⇒ₜ τ)) (x : Term Γ σ) :
    code (f.app x) = (code f).app (code x) := rfl

theorem code_meaning (x : Term Γ σ) (h : x.Unindexed) :
    Bare [] (Equal σ (code x) x) := by
  induction x with
  | var | zero => exact .refl _
  | prim | bin => exact h.elim
  | succ x ih =>
    exact ((ih h).extArg Term.suc).extTrans (.defining (.beta (.succ (.var .zero)) x))
  | app f x ih jh =>
    exact ((ih h.1).fn (code x)).extTrans ((jh h.2).extArg f)
  | lam b ih =>
    rw [Equal]
    exact .gen (((code_lam b).proof.extTrans (ih h)).extTrans b.beta_newest.extSym)
  | recursor a f n ih jh kh =>
    have u := (((ih h.1).extArg Term.recConst).fn (code f)).fn (code n)
    have v := ((jh h.2.1).extArg (Term.recConst.app a)).fn (code n)
    have w := (kh h.2.2).extArg ((Term.recConst.app a).app f)
    exact u.extTrans (v.extTrans (w.extTrans (Term.recConst_apply a f n)))

end Idempotent_Ultrafilters.Higher.Lambda.SK
