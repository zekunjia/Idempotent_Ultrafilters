module

public import Idempotent_Ultrafilters.FcTypes

/-!
# Typed combinator syntax and capture-free substitution

Contexts are lists with the most recent binder first. Terms have no
abstraction constructor. The only primitive functions of positive
numerical arity are specified by primitive recursive maps on tuples.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Ty

abbrev Ctx := List Ty

inductive Var : Ctx → Ty → Type where
  | here {Γ t} : Var (t::Γ) t
  | there {Γ t s} : Var Γ t → Var (s::Γ) t

inductive Term (Γ : Ctx) : Ty → Type where
  | var {t} (v : Var Γ t) : Term Γ t
  | num (a : ℕ) : Term Γ N
  | prim (k : ℕ) (f : Args k → ℕ) (hf : Primrec f) : Term Γ (low (k+1))
  | recursor : Term Γ (arr 0 (arr 2 R))
  | K (r t : ℕ) : Term Γ (arr r (arr t (low r)))
  | S (k : ℕ) : Term Γ (arr (k+2) (arr 1 (low (k+1))))
  | app (n : ℕ) (t : Ty) (f : Term Γ (arr n t)) (x : Term Γ (low n)) : Term Γ t

inductive Form : Ctx → Type where
  | eq {Γ t} (x y : Term Γ t) : Form Γ
  | bot {Γ} : Form Γ
  | imp {Γ} (p q : Form Γ) : Form Γ
  | and {Γ} (p q : Form Γ) : Form Γ
  | all {Γ} (t : Ty) (p : Form (t::Γ)) : Form Γ
  | ex {Γ} (t : Ty) (p : Form (t::Γ)) : Form Γ

variable {Γ Δ : Ctx} {t u : Ty}

abbrev Env (Γ : Ctx) := ∀ {t}, Var Γ t → Val t
abbrev Ren (Γ Δ : Ctx) := ∀ {t}, Var Γ t → Var Δ t
abbrev Sub (Γ Δ : Ctx) := ∀ {t}, Var Γ t → Term Δ t

def push (a : Val t) (e : Env Γ) : Env (t::Γ)
  | _, .here => a
  | _, .there v => e v

def Term.eval (e : Env Γ) : {t : Ty} → Term Γ t → Val t
  | _, .var v => e v
  | _, .num n => n
  | _, .prim _ f h => ⟨f,h.to_comp⟩
  | _, .recursor => Fc.recursor
  | _, .K r t => constFun r t
  | _, .S k => distribute k
  | _, .app n t f x => ap n t (f.eval e) (x.eval e)

def Form.holds : {Γ : Ctx} → Env Γ → Form Γ → Prop
  | _, e, .eq x y => x.eval e = y.eval e
  | _, _, .bot => False
  | _, e, .imp p q => p.holds e → q.holds e
  | _, e, .and p q => p.holds e ∧ q.holds e
  | _, e, .all t p => ∀ x : Val t, p.holds (push x e)
  | _, e, .ex t p => ∃ x : Val t, p.holds (push x e)

def Term.subst (σ : Sub Γ Δ) : {t : Ty} → Term Γ t → Term Δ t
  | _, .var v => σ v
  | _, .num n => .num n
  | _, .prim k f h => .prim k f h
  | _, .recursor => .recursor
  | _, .K r s => .K r s
  | _, .S k => .S k
  | _, .app n t f x => .app n t (f.subst σ) (x.subst σ)

def Term.wk (a : Term Γ t) : Term (u::Γ) t := a.subst (fun v => .var (.there v))

theorem Term.eval_subst (σ : Sub Γ Δ) (e : Env Δ) (a : Term Γ t) :
    (a.subst σ).eval e = a.eval (fun v => (σ v).eval e) := by
  induction a <;> simp_all only [subst,eval] <;> rfl

theorem Term.eval_wk (a : Term Γ t) (x : Val u) (e : Env Γ) :
    a.wk.eval (push x e) = a.eval e := by
  rw [wk,eval_subst]
  rfl

def lift (σ : Sub Γ Δ) : Sub (t::Γ) (t::Δ)
  | _, .here => .var .here
  | _, .there v => (σ v).wk

def plug (a : Term Γ t) : Sub (t::Γ) Γ
  | _, .here => a
  | _, .there v => .var v

def Form.subst : {Γ Δ : Ctx} → Sub Γ Δ → Form Γ → Form Δ
  | _, _, σ, .eq a b => .eq (a.subst σ) (b.subst σ)
  | _, _, _, .bot => .bot
  | _, _, σ, .imp p q => .imp (p.subst σ) (q.subst σ)
  | _, _, σ, .and p q => .and (p.subst σ) (q.subst σ)
  | _, _, σ, .all t p => .all t (p.subst (lift σ))
  | _, _, σ, .ex t p => .ex t (p.subst (lift σ))

def Form.wk (p : Form Γ) : Form (u::Γ) := p.subst (fun v => .var (.there v))

def Form.inst (p : Form (t::Γ)) (x : Term Γ t) : Form Γ := p.subst (plug x)

theorem eval_lift (σ : Sub Γ Δ) (x : Val t) (e : Env Δ) :
    (fun {u} (v : Var (t::Γ) u) => (lift σ v).eval (push x e)) =
      (push x (fun v => (σ v).eval e) : Env (t::Γ)) := by
  funext u v
  cases v with
  | here => rfl
  | there v => exact Term.eval_wk _ _ _

theorem Form.holds_subst (σ : Sub Γ Δ) (e : Env Δ) (p : Form Γ) :
    (p.subst σ).holds e ↔ p.holds (fun v => (σ v).eval e) := by
  induction p generalizing Δ with
  | all t p ih => exact forall_congr' fun x => (ih (lift σ) (push x e)).trans (by rw [eval_lift])
  | ex t p ih => exact exists_congr fun x => (ih (lift σ) (push x e)).trans (by rw [eval_lift])
  | _ => simp_all only [subst,holds,Term.eval_subst]

theorem Form.holds_wk (p : Form Γ) (x : Val u) (e : Env Γ) :
    p.wk.holds (push x e) ↔ p.holds e := by
  rw [wk,holds_subst]
  rfl

theorem Form.holds_inst (p : Form (t::Γ)) (x : Term Γ t) (e : Env Γ) :
    (p.inst x).holds e ↔ p.holds (push (x.eval e) e) := by
  have h : (fun {u} (v : Var (t::Γ) u) => (plug x v).eval e) =
      (push (x.eval e) e : Env (t::Γ)) := by
    funext u v
    cases v <;> rfl
  rw [inst,holds_subst,h]

end Idempotent_Ultrafilters.Higher.Fc
