module

public import Idempotent_Ultrafilters.SearchBudgetProof

/-! # Explicit numerical-loop and combinator programs for the trace -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Budget

variable {Γ Δ : Ctx} {σ τ υ : Ty}

namespace Loops

open Strict

def one : Term Γ N := .succ .zero
def add (x y : Term Γ N) := loop x (.succ (.var .zero)) y
def lower (x : Term Γ N) := loop .zero (.var (.succ .zero)) x
def sub (x y : Term Γ N) := loop x (lower (.var .zero)) y
def gate (x y : Term Γ N) := loop .zero y.wk.wk x
def update (f : Term Γ R) : Term (N::N::Γ) N :=
  gate (f.wk.wk.app (.var (.succ .zero))) (.var .zero)
def run (f : Term Γ R) (i : Term Γ N) := loop one (update f) i
def scan (f : Term Γ R) : Term Γ R := .lam (run f.wk (.var .zero))
def bar (f : Term Γ R) : Term Γ R := .lam (sub one (f.wk.app (.var .zero)))

end Loops

namespace Combs

open Term

def compose (f : Term Γ (τ ⇒ₜ υ)) (g : Term Γ (σ ⇒ₜ τ)) : Term Γ (σ ⇒ₜ υ) :=
  ((S σ τ υ).app ((K (τ ⇒ₜ υ) σ).app f)).app g

def one : Term Γ N := suc.app zero
def inc : Term Γ (N ⇒ₜ R) := (K R N).app suc
def add (x y : Term Γ N) := ((recConst.app x).app inc).app y
def pred : Term Γ R := (recConst.app zero).app (K N N)
def lower (x : Term Γ N) := pred.app x
def dec : Term Γ (N ⇒ₜ R) := (K R N).app pred
def minus (x : Term Γ N) := (recConst.app x).app dec
def sub (x y : Term Γ N) := (minus x).app y

/-- On arguments y, x this iterates the constant step returning y,
with initial value zero and counter x. -/
def reverseGate : Term Γ (N ⇒ₜ R) :=
  compose (recConst.app zero) (compose (K R N) (K N N))

def signal : Term Γ (N ⇒ₜ R) := compose ((S N N N).app reverseGate) (K N N)
def gate (x y : Term Γ N) := (signal.app x).app y
def scan (f : Term Γ R) := (recConst.app one).app (compose signal f)
def bar (f : Term Γ R) := compose (minus one) f

end Combs

inductive Syntax
  | loops
  | combs

namespace Syntax

def next (l : Syntax) (x : Term Γ N) := match l with
  | loops => x.succ
  | combs => Term.suc.app x

def term (l : Syntax) : {σ : Ty} → Expr Γ σ → Term Γ σ
  | _, .var v => .var v
  | _, .zero => .zero
  | _, .succ x => l.next (l.term x)
  | _, .app f i => .app (l.term f) (l.term i)
  | _, .ask u f => .app (l.term u) (l.term f)
  | _, .add x y => (match l with | loops => Loops.add | combs => Combs.add) (l.term x) (l.term y)
  | _, .lower x => (match l with | loops => Loops.lower | combs => Combs.lower) (l.term x)
  | _, .sub x y => (match l with | loops => Loops.sub | combs => Combs.sub) (l.term x) (l.term y)
  | _, .gate x y => (match l with | loops => Loops.gate | combs => Combs.gate) (l.term x) (l.term y)
  | _, .scan f => (match l with | loops => Loops.scan | combs => Combs.scan) (l.term f)
  | _, .bar f => (match l with | loops => Loops.bar | combs => Combs.bar) (l.term f)

def form (l : Syntax) : {Γ : Ctx} → Sentence Γ → Form Γ
  | _, .eq x y => .eq (l.term x) (l.term y)
  | _, .bot => .bot
  | _, .imp p q => .imp (l.form p) (l.form q)
  | _, .and p q => .and (l.form p) (l.form q)
  | _, .all (t := t) _ p => .all t (l.form p)
  | _, .ex (t := t) _ p => .ex t (l.form p)

def ctx (l : Syntax) (H : List (Sentence Γ)) := H.map l.form

def subst (l : Syntax) (s : Sub Γ Δ) : Subst Γ Δ := fun v => l.term (s v)

theorem term_subst (l : Syntax) (x : Expr Γ σ) (s : Sub Γ Δ) :
    l.term (x.subst s) = (l.term x).subst (l.subst s) := by
  cases l
  · induction x <;>
      simp_all only [Expr.subst,term,next,Loops.add,Loops.lower,Loops.sub,Loops.gate,
        Loops.scan,Loops.bar,Loops.run,Loops.update,Strict.loop,Term.subst,Term.wk_subst] <;> rfl
  · induction x <;>
      simp_all only [Expr.subst,term,next,Combs.add,Combs.lower,Combs.sub,Combs.gate,
        Combs.scan,Combs.bar,Combs.minus,Combs.compose,Term.subst] <;> rfl

theorem term_wk (l : Syntax) (x : Expr Γ σ) :
    l.term (x.wk (σ := τ)) = (l.term x).wk := by
  rw [Expr.wk,term_subst,Term.wk_eq_subst]
  rfl

theorem subst_lift (l : Syntax) (s : Sub Γ Δ) :
    @subst (σ::Γ) (σ::Δ) l (Expr.lift s) = @Subst.lift Γ Δ σ (l.subst s) := by
  funext _ v
  cases v with
  | zero => rfl
  | succ v => exact l.term_wk (s v)

theorem form_subst (l : Syntax) (p : Sentence Γ) (s : Sub Γ Δ) :
    l.form (p.subst s) = (l.form p).subst (l.subst s) := by
  induction p generalizing Δ <;>
    simp_all only [Sentence.subst,form,Form.subst,term_subst,subst_lift]

theorem subst_single (l : Syntax) (x : Expr Γ σ) :
    @subst (σ::Γ) Γ l (Expr.plug x) = @Subst.single Γ σ (l.term x) := by
  funext _ v
  cases v <;> rfl

theorem term_inst (l : Syntax) (b : Expr (σ::Γ) τ) (x : Expr Γ σ) :
    l.term (b.inst x) = (l.term b).inst (l.term x) := by
  rw [Expr.inst,term_subst,subst_single,Term.inst]

theorem form_inst (l : Syntax) (p : Sentence (σ::Γ)) (x : Expr Γ σ) :
    l.form (p.inst x) = (l.form p).inst (l.term x) := by
  rw [Sentence.inst,form_subst,subst_single,Form.inst]

theorem form_wk (l : Syntax) (p : Sentence Γ) :
    l.form (p.wk (t := σ)) = (l.form p).wk := by
  rw [Sentence.wk,form_subst]
  rfl

theorem ctx_up (l : Syntax) (H : List (Sentence Γ)) (t : Ty) :
    l.ctx (extend H t) = up (l.ctx H) t := by
  simp only [ctx,extend,up,List.map_map,Function.comp_def,form_wk]

theorem form_qf (l : Syntax) {p : Sentence Γ} (h : p.QFree) : QF (l.form p) := by
  induction h with
  | eq => exact .eq ..
  | bot => exact .bot
  | imp _ _ i j => exact .imp i j

theorem choice_exact (l : Syntax) (u : Var Γ F) :
    l.form (select u) = choice R (l.form (matrix u)) := by
  cases l <;> rfl

end Syntax

end Idempotent_Ultrafilters.Higher.Lambda.Budget
