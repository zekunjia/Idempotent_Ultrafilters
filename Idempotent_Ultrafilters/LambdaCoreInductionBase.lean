module

public import Idempotent_Ultrafilters.LambdaCoreCompare

/-!
# Numerical witnesses over arbitrary finite-type parameters

Substitutions carry the parameter context through intervening binders. A
matrix has two additional inputs: its argument and the numerical witness.
All operations here use the calculus without indexed arithmetic equations.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.CoreSearch.Induction

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

def push (x : Term Δ σ) (ρ : Subst Γ Δ) : Subst (σ::Γ) Δ
  | _, .zero => x
  | _, .succ v => ρ v

def shift (ρ : Subst Γ Δ) : Subst Γ (τ::Δ) := fun v => (ρ v).wk

def headVar : Term (σ::Γ) σ := .var .zero

theorem push_id : @Eq (Subst (σ::Γ) (σ::Γ)) (push headVar (shift Term.var)) Term.var := by
  funext _ v
  cases v <;> rfl

theorem push_lift (ρ : Subst Γ Δ) :
    @Eq (Subst (σ::Γ) (σ::Δ)) (push headVar (shift ρ)) (Subst.lift ρ) := by
  funext _ v
  cases v <;> rfl

theorem inst_push (p : Form (σ::Γ)) (ρ : Subst Γ Δ) (x : Term Δ σ) :
    (p.subst (Subst.lift ρ)).inst x = p.subst (push x ρ) := by
  rw [Form.inst,Form.subst_subst]
  congr 1
  funext _ v
  cases v with
  | zero => rfl
  | succ v => exact (ρ v).drop_wk x

theorem wk_push (p : Form Γ) (ρ : Subst Γ Δ) (x : Term Δ σ) :
    p.wk.subst (push x ρ) = p.subst ρ := by
  rw [Form.wk,Form.subst_subst]
  rfl

theorem advance_push (p : Form (N::Γ)) (ρ : Subst Γ Δ) (i : Term Δ N) :
    (p.subst advance).subst (push i ρ) = p.subst (push i.succ ρ) := by
  rw [Form.subst_subst]
  congr 1
  funext _ v
  cases v <;> rfl

def point (p : Form (N::σ::Γ)) (ρ : Subst Γ Δ) (x : Term Δ σ) (y : Term Δ N) :=
  p.subst (push y (push x ρ))

def row (p : Form (N::σ::Γ)) (ρ : Subst Γ Δ) (x : Term Δ σ) :=
  (Form.ex N p).subst (push x ρ)

def selects (p : Form (N::σ::Γ)) (ρ : Subst Γ Δ) (f : Term Δ (σ ⇒ₜ N)) :=
  (Form.all σ (p.subst (choose σ))).subst (push f ρ)

theorem point_subst (p : Form (N::σ::Γ)) (ρ : Subst Γ Δ) (x : Term Δ σ)
    (y : Term Δ N) (θ : Subst Δ Θ) :
    (point p ρ x y).subst θ =
      point p (fun v => (ρ v).subst θ) (x.subst θ) (y.subst θ) := by
  rw [point,Form.subst_subst,point]
  congr 1
  funext _ v
  match v with
  | .zero | .succ .zero | .succ (.succ _) => rfl

theorem point_inst (p : Form (N::σ::Γ)) (ρ : Subst Γ Δ)
    (x : Term (τ::Δ) σ) (y : Term (τ::Δ) N) (z : Term Δ τ) :
    (point p (shift ρ) x y).inst z = point p ρ (x.inst z) (y.inst z) := by
  rw [Form.inst,point_subst]
  have e : @Eq (Subst Γ Δ) (fun v => (shift ρ v).subst (Subst.single z)) ρ := by
    funext _ v
    exact (ρ v).drop_wk z
  rw [e]
  rfl

theorem select_body (p : Form (N::σ::Γ)) (ρ : Subst Γ Δ)
    (f : Term Δ (σ ⇒ₜ N)) (x : Term Δ σ) :
    (p.subst (choose σ)).subst (push x (push f ρ)) = point p ρ x (f.app x) := by
  rw [Form.subst_subst,point]
  congr 1
  funext _ v
  match v with
  | .zero | .succ .zero | .succ (.succ _) => rfl

theorem shift_selects (p : Form (N::σ::Γ)) (ρ : Subst Γ Δ) (f : Term Δ (σ ⇒ₜ N)) :
    (selects p ρ f).wk (τ := τ) = selects p (shift ρ) f.wk := by
  rw [selects,Form.subst_wk,selects]
  congr 1
  funext _ v
  cases v <;> rfl

variable {H : List (Form Δ)} {p : Form (N::σ::Γ)} {ρ : Subst Γ Δ}
  {x x' : Term Δ σ} {y z : Term Δ N} {f : Term Δ (σ ⇒ₜ N)}

theorem all_at {q : Form (σ::Γ)} (d : Bare H ((Form.all σ q).subst ρ))
    (x : Term Δ σ) : Bare H (q.subst (push x ρ)) := by
  rw [← inst_push]
  exact .spec x d

theorem ex_at {q : Form (σ::Γ)} (x : Term Δ σ) (d : Bare H (q.subst (push x ρ))) :
    Bare H ((Form.ex σ q).subst ρ) := by
  rw [← inst_push] at d
  exact .witness x d

theorem produce (d : Bare H (point p ρ x y)) : Bare H (row p ρ x) :=
  ex_at y d

theorem select_at (d : Bare H (selects p ρ f)) (x : Term Δ σ) :
    Bare H (point p ρ x (f.app x)) := by
  rw [← select_body]
  exact all_at d x

theorem select_intro (d : Bare (up H σ) (point p (shift ρ) headVar (f.wk.app headVar))) :
    Bare H (selects p ρ f) := by
  rw [← select_body] at d
  have e : @Eq (Subst (σ::(σ ⇒ₜ N)::Γ) (σ::Δ))
      (push headVar (push f.wk (shift ρ))) (Subst.lift (push f ρ)) := by
    funext _ v
    match v with
    | .zero | .succ .zero | .succ (.succ _) => rfl
  rw [e] at d
  exact .gen d

theorem change_input (e : Bare H (Equal σ x x')) (d : Bare H (point p ρ x y)) :
    Bare H (point p ρ x' y) := by
  have t := Proof.replace (point p (shift ρ) headVar y.wk) e
  rw [point_inst,point_inst,Term.drop_wk,Term.drop_wk] at t
  exact t d

theorem change_output (e : Bare H (.eq y z)) (d : Bare H (point p ρ x y)) :
    Bare H (point p ρ x z) := by
  have t := Proof.replace (p.subst (Subst.lift (push x ρ))) e
  rw [inst_push,inst_push] at t
  exact t d

end Idempotent_Ultrafilters.Higher.Lambda.CoreSearch.Induction
