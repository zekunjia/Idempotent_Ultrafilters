module

public import Idempotent_Ultrafilters.FullTypeEvaluation

/-! # Substitution and extensional equality in the internal hierarchy -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.FullType

open ForcingName Higher.Lambda
open scoped Classical

noncomputable section

variable {M : Set V} {k : ℕ} {Γ Δ : Ctx} {σ τ : Ty}

variable {ρ : Values Γ} {η : Values Δ}

theorem eval_rename (M : Set V) (p : Expr Γ σ) (u : Ren Γ Δ)
    (e : ∀ t (v : Var Γ t), η _ (u v) = ρ _ v) :
    eval M (p.rename u) η = eval M p ρ := by
  induction p generalizing Δ with
  | var v => exact e _ v
  | app f x ih jh => rw [Higher.Lambda.Term.rename,eval,eval,ih u e,jh u e]
  | lam p ih =>
    rw [Higher.Lambda.Term.rename,eval,eval]
    apply congrArg (build M _ _)
    funext x
    apply ih
    intro t i
    cases i with
    | zero => rfl
    | succ j => exact e _ j
  | zero | prim | bin => rfl
  | succ n ih => rw [Higher.Lambda.Term.rename,eval,eval,ih u e]
  | recursor a f n ih jh kh =>
    rw [Higher.Lambda.Term.rename,eval,eval,ih u e,jh u e,kh u e]

@[simp] theorem eval_wk (M : Set V) (p : Expr Γ σ) (ρ : Values Γ) (τ : Ty) (x : V) :
    eval M p.wk (push ρ τ x) = eval M p ρ :=
  eval_rename M p Var.succ (fun _ _ => rfl)

def Agrees (M : Set V) (s : Subst Γ Δ) (ρ : Values Γ) (η : Values Δ) :=
  ∀ t (v : Var Γ t), eval M (s v) η = ρ t v

theorem Agrees.push {s : Subst Γ Δ} (e : Agrees M s ρ η) (σ : Ty) (a : V) :
    Agrees M (Subst.lift s) (push ρ σ a) (push η σ a) := by
  intro t i
  cases i with
  | zero => rfl
  | succ v => exact (eval_wk M (s v) η σ a).trans (e _ v)

theorem eval_subst (M : Set V) (p : Expr Γ σ) (u : Subst Γ Δ) (e : Agrees M u ρ η) :
    eval M (p.subst u) η = eval M p ρ := by
  induction p generalizing Δ with
  | var v => exact e _ v
  | app f x ih jh => rw [Higher.Lambda.Term.subst,eval,eval,ih u e,jh u e]
  | lam p ih =>
    rw [Higher.Lambda.Term.subst,eval,eval]
    apply congrArg (build M _ _)
    exact funext fun x => ih _ (e.push _ x)
  | zero | prim | bin => rfl
  | succ n ih => rw [Higher.Lambda.Term.subst,eval,eval,ih u e]
  | recursor a f n ih jh kh =>
    rw [Higher.Lambda.Term.subst,eval,eval,ih u e,jh u e,kh u e]

theorem sat_substitution (M : Set V) (p : Form Γ) (u : Subst Γ Δ) (e : Agrees M u ρ η) :
    sat M (p.subst u) η ↔ sat M p ρ := by
  induction p generalizing Δ with
  | eq x y => rw [Form.subst,sat,sat,eval_subst M x u e,eval_subst M y u e]
  | bot => rfl
  | imp _ _ ih jh => exact imp_congr (ih u e) (jh u e)
  | and _ _ ih jh => exact and_congr (ih u e) (jh u e)
  | all t _ ih =>
    rw [Form.subst,sat,sat]
    exact forall_congr' fun x => forall_congr' fun _ => ih _ (e.push t x)
  | ex t _ ih =>
    rw [Form.subst,sat,sat]
    exact exists_congr fun x => and_congr_right fun _ => ih _ (e.push t x)

@[simp] theorem sat_wk (M : Set V) (p : Form Γ) (ρ : Values Γ) (t : Ty) (x : V) :
    sat M p.wk (push ρ t x) ↔ sat M p ρ :=
  sat_substitution M p (fun v => .var (.succ v)) (fun _ _ => rfl)

theorem single (M : Set V) (ρ : Values Γ) (x : Expr Γ σ) :
    Agrees M (Subst.single x) (push ρ σ (eval M x ρ)) ρ := by
  intro t i
  cases i <;> rfl

@[simp] theorem sat_inst (M : Set V) (p : Form (σ::Γ)) (x : Expr Γ σ) (ρ : Values Γ) :
    sat M (p.inst x) ρ ↔ sat M p (push ρ σ (eval M x ρ)) :=
  sat_substitution M p _ (single M ρ x)

theorem beta (h : TransitiveZF M) (r : Valid M ρ) (p : Expr (σ::Γ) τ) {x : V}
    (hx : x ∈ dom M σ) : val (eval M (.lam p) ρ) x = eval M p (push ρ σ x) :=
  build_apply (F := fun x => eval M p (push ρ σ x)) hx (typed h (r.push hx) p)

theorem sat_equal (h : TransitiveZF M) (r : Valid M ρ) (x y : Expr Γ σ) :
    sat M (Equal σ x y) ρ ↔ eval M x ρ = eval M y ρ := by
  induction σ generalizing Γ with
  | N => rfl
  | arr σ τ _ ih =>
    rw [Equal,sat]
    constructor
    · intro e
      apply arrow_ext (typed h r x) (typed h r y)
      intro a ha
      have g := (ih (r.push ha) _ _).mp (e a ha)
      simpa only [eval,eval_wk,push] using g
    · intro e a ha
      apply (ih (r.push ha) _ _).mpr
      simp only [eval,eval_wk,e]

theorem equation (h : TransitiveZF M) (r : Valid M ρ) {x y : Expr Γ σ}
    (a : Equation Γ x y .recursion) : eval M x ρ = eval M y ρ := by
  cases a with
  | recZero => simp only [eval,num_nat,run]
  | recStep a f n => simp only [eval,num_nat,run,nat_num (typed h r n)]
  | beta b t =>
    exact (beta h r b (typed h r t)).trans (eval_subst M b _ (single M ρ t)).symm
  | eta f =>
    apply arrow_ext (typed h r _) (typed h r f)
    intro a ha
    rw [beta h r _ ha,eval,eval_wk]
    rfl
  | K _ z =>
    rw [Higher.Lambda.Term.K,eval,eval,beta h r _ (typed h r y),
      beta h (r.push (typed h r y)) _ (typed h r z)]
    rfl
  | S f g x =>
    have a := r.push (typed h r f)
    have b := a.push (typed h r g)
    rw [Higher.Lambda.Term.S,eval,eval,eval,beta h r _ (typed h r f),
      beta h a _ (typed h r g),beta h b _ (typed h r x)]
    rfl

end

end Idempotent_Ultrafilters.Universe.FullType
