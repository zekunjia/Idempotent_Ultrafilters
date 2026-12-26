module

public import Idempotent_Ultrafilters.LambdaFusion
public import Idempotent_Ultrafilters.LambdaFormSubst

/-! # Syntactic substitution and weakening for finite-type formulas -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {τ υ : Ty}

private theorem lift_comp (ρ : Subst Γ Δ) (θ : Subst Δ Θ) :
    (fun {σ} (v : Var (τ :: Γ) σ) =>
      ((Subst.lift ρ) v).subst (Subst.lift θ)) =
    @Subst.lift Γ Θ τ (fun v => (ρ v).subst θ) := by
  funext _ v
  cases v with
  | zero => rfl
  | succ v => exact (ρ v).wk_subst θ

namespace Form

theorem subst_subst (p : Form Γ) (ρ : Subst Γ Δ) (θ : Subst Δ Θ) :
    (p.subst ρ).subst θ = p.subst (fun v => (ρ v).subst θ) := by
  induction p generalizing Δ Θ with
  | eq x y => rw [subst,subst,subst,x.subst_subst,y.subst_subst]
  | bot => rfl
  | imp _ _ ih jh | and _ _ ih jh => rw [subst,subst,subst,ih,jh]
  | all _ _ ih | ex _ _ ih => rw [subst,subst,subst,ih,lift_comp]

@[simp] theorem subst_id (p : Form Γ) : p.subst Term.var = p := by
  have id {Δ : Ctx} {σ : Ty} : @Subst.lift Δ Δ σ Term.var = @Term.var (σ :: Δ) := by
    funext _ v
    cases v <;> rfl
  induction p with
  | eq x y => rw [subst,x.subst_id,y.subst_id]
  | bot => rfl
  | imp _ _ ih jh | and _ _ ih jh => rw [subst,ih,jh]
  | all _ _ ih | ex _ _ ih => rw [subst,id,ih]

theorem subst_wk (p : Form Γ) (ρ : Subst Γ Δ) :
    (p.subst ρ).wk (τ := τ) = p.subst (fun v => (ρ v).wk) := by
  rw [wk,subst_subst]
  congr 1
  funext _ v
  exact (ρ v).wk_eq_subst.symm

theorem wk_subst (p : Form Γ) (ρ : Subst Γ Δ) :
    (p.wk (τ := τ)).subst (Subst.lift ρ) = (p.subst ρ).wk := by
  rw [wk,subst_subst,subst_wk]
  rfl

@[simp] theorem drop_wk (p : Form Γ) (x : Term Γ τ) : p.wk.inst x = p := by
  rw [inst,wk,subst_subst]
  exact p.subst_id

theorem drop_middle (p : Form Γ) (x : Term Γ τ) :
    (p.wk.wk (τ := υ)).subst (Subst.lift (Subst.single x)) = p.wk := by
  rw [wk_subst,show p.wk.subst (Subst.single x) = p from p.drop_wk x]

theorem inst_subst (p : Form (τ :: Γ)) (x : Term Γ τ) (ρ : Subst Γ Δ) :
    (p.inst x).subst ρ = (p.subst (Subst.lift ρ)).inst (x.subst ρ) := by
  rw [inst,inst,subst_subst,subst_subst]
  congr 1
  funext _ v
  cases v with
  | zero => rfl
  | succ v => exact ((ρ v).drop_wk _).symm

theorem inst_wk (p : Form (τ :: Γ)) (x : Term Γ τ) :
    (p.inst x).wk (τ := υ) =
      (p.subst (Subst.lift (fun v => .var (.succ v)))).inst x.wk := by
  rw [wk,inst_subst,Term.wk_eq_subst]

theorem all_inst (p : Form (υ :: τ :: Γ)) (x : Term Γ τ) :
    (Form.all υ p).inst x = .all υ (p.subst (Subst.lift (Subst.single x))) := rfl

theorem ex_inst (p : Form (υ :: τ :: Γ)) (x : Term Γ τ) :
    (Form.ex υ p).inst x = .ex υ (p.subst (Subst.lift (Subst.single x))) := rfl

end Form

end Idempotent_Ultrafilters.Higher.Lambda
