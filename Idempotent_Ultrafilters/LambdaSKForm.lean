module

public import Idempotent_Ultrafilters.LambdaSKDefining
public import Idempotent_Ultrafilters.LambdaSKTransferProof
public import Idempotent_Ultrafilters.LambdaSKSound

/-! # Formulas over the pure combinatory basis -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.SK

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

noncomputable def translate : {Γ : Ctx} → Form Γ → Form Γ
  | _, .eq x y => .eq (code x) (code y)
  | _, .bot => .bot
  | _, .imp p q => .imp (translate p) (translate q)
  | _, .and p q => .and (translate p) (translate q)
  | _, .all t p => .all t (translate p)
  | _, .ex t p => .ex t (translate p)

theorem translate_qf {p : Form Γ} (a : QF p) : QF (translate p) := by
  induction a with
  | eq => exact .eq ..
  | bot => exact .bot
  | imp _ _ ih jh => exact .imp ih jh
  | and _ _ ih jh => exact .and ih jh

theorem Correspond.form {r s : Subst Γ Δ} (h : Correspond r s) (p : Form Γ) :
    EqForm (translate (p.subst s)) ((translate p).subst r) := by
  induction p generalizing Δ with
  | eq x y => exact .eq (h.term x).symm (h.term y).symm
  | bot => exact .bot
  | imp _ _ ih jh => exact .imp (ih h) (jh h)
  | and _ _ ih jh => exact .and (ih h) (jh h)
  | all _ _ ih => exact .all (ih h.lift)
  | ex _ _ ih => exact .ex (ih h.lift)

theorem translate_legal (p : Form Γ) : Legal (translate p) := by
  have e : Correspond (Γ := Γ) Term.var Term.var := fun _ => .refl (.var _)
  have d := e.form p
  rwa [Form.subst_id,Form.subst_id] at d

theorem translate_equal (x y : Term Γ σ) {x' y' : Term Γ σ}
    (a : Conv (code x) x') (b : Conv (code y) y') :
    EqForm (translate (Equal σ x y)) (Equal σ x' y') := by
  induction σ generalizing Γ with
  | N => exact .eq a b
  | arr σ τ _ ih =>
    rw [Equal,translate,Equal]
    exact .all (ih _ _ (.app ((code_wk x).symm.trans a.wk) (.refl (.var _)))
      (.app ((code_wk y).symm.trans b.wk) (.refl (.var _))))

end Idempotent_Ultrafilters.Higher.Lambda.SK
