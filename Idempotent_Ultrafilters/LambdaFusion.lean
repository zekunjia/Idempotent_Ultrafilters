module

public import Idempotent_Ultrafilters.LambdaSubst

/-!
# Syntactic substitution and weakening for typed terms

The equations hold as equalities of syntax trees, independently of
the interpretation of types. Simultaneous substitution is lifted past
every abstraction; in the successor-variable case this uses commutation
of weakening with the lifted operation.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ υ : Ty}

namespace Term

theorem rename_rename (a : Term Γ σ) (ρ : Ren Γ Δ) (θ : Ren Δ Θ) :
    (a.rename ρ).rename θ = a.rename (fun v => θ (ρ v)) := by
  induction a generalizing Δ Θ with
  | var | zero | prim | bin => rfl
  | app _ _ ih jh => rw [rename,rename,rename,ih,jh]
  | succ _ ih => rw [rename,rename,rename,ih]
  | recursor _ _ _ ih jh kh => rw [rename,rename,rename,ih,jh,kh]
  | lam t ih =>
    rw [rename,rename,rename,ih]
    congr 2
    funext _ v
    cases v <;> rfl

theorem rename_subst (a : Term Γ σ) (ρ : Ren Γ Δ) (θ : Subst Δ Θ) :
    (a.rename ρ).subst θ = a.subst (fun v => θ (ρ v)) := by
  induction a generalizing Δ Θ with
  | var | zero | prim | bin => rfl
  | app _ _ ih jh => rw [rename,subst,subst,ih,jh]
  | succ _ ih => rw [rename,subst,subst,ih]
  | recursor _ _ _ ih jh kh => rw [rename,subst,subst,ih,jh,kh]
  | lam t ih =>
    rw [rename,subst,subst,ih]
    congr 2
    funext _ v
    cases v <;> rfl

theorem subst_rename (a : Term Γ σ) (ρ : Subst Γ Δ) (θ : Ren Δ Θ) :
    (a.subst ρ).rename θ = a.subst (fun v => (ρ v).rename θ) := by
  induction a generalizing Δ Θ with
  | var | zero | prim | bin => rfl
  | app _ _ ih jh => rw [subst,rename,subst,ih,jh]
  | succ _ ih => rw [subst,rename,subst,ih]
  | recursor _ _ _ ih jh kh => rw [subst,rename,subst,ih,jh,kh]
  | lam t ih =>
    rw [subst,rename,subst,ih]
    congr 2
    funext _ v
    cases v with
    | zero => rfl
    | succ v =>
      rw [Subst.lift,Subst.lift,wk,wk,rename_rename,rename_rename]
      rfl

theorem subst_wk (a : Term Γ σ) (ρ : Subst Γ Δ) :
    (a.subst ρ).wk (τ := τ) = a.subst (fun v => (ρ v).wk) :=
  a.subst_rename ρ Var.succ

theorem wk_subst (a : Term Γ σ) (ρ : Subst Γ Δ) :
    (a.wk (τ := τ)).subst (Subst.lift ρ) = (a.subst ρ).wk := by
  rw [wk,rename_subst,subst_wk]
  rfl

theorem subst_subst (a : Term Γ σ) (ρ : Subst Γ Δ) (θ : Subst Δ Θ) :
    (a.subst ρ).subst θ = a.subst (fun v => (ρ v).subst θ) := by
  induction a generalizing Δ Θ with
  | var | zero | prim | bin => rfl
  | app _ _ ih jh => rw [subst,subst,subst,ih,jh]
  | succ _ ih => rw [subst,subst,subst,ih]
  | recursor _ _ _ ih jh kh => rw [subst,subst,subst,ih,jh,kh]
  | lam t ih =>
    rw [subst,subst,subst,ih]
    congr 2
    funext _ v
    cases v with
    | zero => rfl
    | succ v => exact wk_subst (ρ v) θ

@[simp] theorem subst_id (a : Term Γ σ) : a.subst Term.var = a := by
  induction a with
  | var | zero | prim | bin => rfl
  | app _ _ ih jh => rw [subst,ih,jh]
  | succ _ ih => rw [subst,ih]
  | recursor _ _ _ ih jh kh => rw [subst,ih,jh,kh]
  | @lam Γ σ τ t ih =>
    have id : @Subst.lift Γ Γ σ Term.var = @Term.var (σ :: Γ) := by
      funext _ v
      cases v <;> rfl
    rw [subst,id,ih]

theorem wk_eq_subst (a : Term Γ σ) :
    a.wk (τ := τ) = a.subst (fun v => .var (.succ v)) := by
  have e := a.subst_wk (τ := τ) Term.var
  rw [subst_id] at e
  exact e

@[simp] theorem drop_wk (a : Term Γ σ) (x : Term Γ τ) : a.wk.inst x = a := by
  rw [inst,wk,rename_subst]
  exact a.subst_id

theorem drop_middle (a : Term Γ σ) (x : Term Γ τ) :
    (a.wk.wk (τ := υ)).subst (Subst.lift (Subst.single x)) = a.wk := by
  rw [wk_subst,show a.wk.subst (Subst.single x) = a from a.drop_wk x]

theorem inst_subst (a : Term (τ :: Γ) σ) (x : Term Γ τ) (ρ : Subst Γ Δ) :
    (a.inst x).subst ρ = (a.subst (Subst.lift ρ)).inst (x.subst ρ) := by
  rw [inst,inst,subst_subst,subst_subst]
  congr 1
  funext _ v
  cases v with
  | zero => rfl
  | succ v => exact ((ρ v).drop_wk _).symm

theorem inst_wk (a : Term (τ :: Γ) σ) (x : Term Γ τ) :
    (a.inst x).wk (τ := υ) =
      (a.subst (Subst.lift (fun v => .var (.succ v)))).inst x.wk := by
  rw [wk_eq_subst,inst_subst,wk_eq_subst]

@[simp] theorem app_inst (a : Term (τ :: Γ) (υ ⇒ₜ σ)) (b : Term (τ :: Γ) υ)
    (x : Term Γ τ) : (a.app b).inst x = (a.inst x).app (b.inst x) := rfl

theorem lam_inst (a : Term (υ :: τ :: Γ) σ) (x : Term Γ τ) :
    a.lam.inst x = (a.subst (Subst.lift (Subst.single x))).lam := rfl

end Term

end Idempotent_Ultrafilters.Higher.Lambda
