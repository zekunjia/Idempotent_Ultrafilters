module

public import Idempotent_Ultrafilters.FcRules

/-! # Composition and weakening for substitutions of typed combinator terms -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

variable {Γ Δ Θ : Ctx} {t u : Ty}

namespace Term

theorem subst_subst (a : Term Γ t) (ρ : Sub Γ Δ) (θ : Sub Δ Θ) :
    (a.subst ρ).subst θ = a.subst (fun v => (ρ v).subst θ) := by
  induction a with
  | app _ _ _ _ ih jh => rw [subst,subst,subst,ih,jh]
  | _ => rfl

@[simp] theorem subst_id (a : Term Γ t) : a.subst Term.var = a := by
  induction a with
  | app _ _ _ _ ih jh => rw [subst,ih,jh]
  | _ => rfl

theorem subst_wk (a : Term Γ t) (ρ : Sub Γ Δ) :
    (a.subst ρ).wk (u := u) = a.subst (fun v => (ρ v).wk) :=
  a.subst_subst ρ (fun v => .var (.there v))

theorem wk_subst (a : Term Γ t) (ρ : Sub Γ Δ) :
    (a.wk (u := u)).subst (lift ρ) = (a.subst ρ).wk := by
  rw [wk,subst_subst,subst_wk]
  rfl

end Term

private theorem lift_comp (ρ : Sub Γ Δ) (θ : Sub Δ Θ) :
    (fun {σ} (v : Var (t :: Γ) σ) =>
      ((lift ρ) v).subst (lift θ)) =
    @lift Γ Θ t (fun v => (ρ v).subst θ) := by
  funext _ v
  cases v with
  | here => rfl
  | there v => exact (ρ v).wk_subst θ

namespace Form

theorem subst_subst (p : Form Γ) (ρ : Sub Γ Δ) (θ : Sub Δ Θ) :
    (p.subst ρ).subst θ = p.subst (fun v => (ρ v).subst θ) := by
  induction p generalizing Δ Θ with
  | eq x y => rw [subst,subst,subst,x.subst_subst,y.subst_subst]
  | bot => rfl
  | imp _ _ ih jh | and _ _ ih jh => rw [subst,subst,subst,ih,jh]
  | all _ _ ih | ex _ _ ih => rw [subst,subst,subst,ih,lift_comp]

@[simp] theorem subst_id (p : Form Γ) : p.subst Term.var = p := by
  have id {Δ : Ctx} {σ : Ty} : @lift Δ Δ σ Term.var = @Term.var (σ :: Δ) := by
    funext _ v
    cases v <;> rfl
  induction p with
  | eq x y => rw [subst,x.subst_id,y.subst_id]
  | bot => rfl
  | imp _ _ ih jh | and _ _ ih jh => rw [subst,ih,jh]
  | all _ _ ih | ex _ _ ih => rw [subst,id,ih]

theorem subst_wk (p : Form Γ) (ρ : Sub Γ Δ) :
    (p.subst ρ).wk (u := t) = p.subst (fun v => (ρ v).wk) := by
  rw [wk,subst_subst]
  rfl

theorem wk_subst (p : Form Γ) (ρ : Sub Γ Δ) :
    (p.wk (u := t)).subst (lift ρ) = (p.subst ρ).wk := by
  rw [wk,subst_subst,subst_wk]
  rfl

@[simp] theorem drop_wk (p : Form Γ) (x : Term Γ t) : p.wk.inst x = p := by
  rw [inst,wk,subst_subst]
  exact p.subst_id

theorem drop_middle (p : Form Γ) (x : Term Γ t) :
    (p.wk.wk (u := u)).subst (lift (plug x)) = p.wk := by
  rw [wk_subst,show p.wk.subst (plug x) = p from p.drop_wk x]

theorem inst_subst (p : Form (t :: Γ)) (x : Term Γ t) (ρ : Sub Γ Δ) :
    (p.inst x).subst ρ = (p.subst (lift ρ)).inst (x.subst ρ) := by
  rw [inst,inst,subst_subst,subst_subst]
  congr 1
  funext _ v
  cases v with
  | here => rfl
  | there v => exact ((ρ v).drop_wk _).symm

theorem inst_wk (p : Form (t :: Γ)) (x : Term Γ t) :
    (p.inst x).wk (u := u) =
      (p.subst (lift (fun v => .var (.there v)))).inst x.wk := by
  rw [wk,inst_subst]
  rfl

theorem all_inst (p : Form (u :: t :: Γ)) (x : Term Γ t) :
    (Form.all u p).inst x = .all u (p.subst (lift (plug x))) := rfl

theorem ex_inst (p : Form (u :: t :: Γ)) (x : Term Γ t) :
    (Form.ex u p).inst x = .ex u (p.subst (lift (plug x))) := rfl

theorem inst_up (p : Form (t :: Γ)) :
    (p.subst (lift (fun v => .var (Var.there (s := t) v)))).inst (.var .here) = p := by
  rw [inst,subst_subst]
  conv => rhs; rw [← p.subst_id]
  congr 1
  funext _ v
  cases v <;> rfl

end Form

end Idempotent_Ultrafilters.Higher.Fc
