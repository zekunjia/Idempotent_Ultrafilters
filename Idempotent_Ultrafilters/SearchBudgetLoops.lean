module

public import Idempotent_Ultrafilters.SearchBudgetCombinators

/-! # Numerical beta and loop equations for the three-sort expansion -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Budget.Loops

open Strict Term

variable {Γ : Ctx} {σ : Ty}

inductive Eval {Γ : Ctx} : Term Γ N → Term Γ N → Prop where
  | beta {b : Term (N::Γ) N} {x : Term Γ N} :
      Fit b → Fit x → Eval (b.lam.app x) (b.inst x)
  | start {a : Term Γ N} {b : Term (N::N::Γ) N} :
      Fit a → Fit b → Eval (loop a b .zero) a
  | step {a i : Term Γ N} {b : Term (N::N::Γ) N} :
      Fit a → Fit b → Fit i → Eval (loop a b i.succ) ((b.inst (loop a b i).wk).inst i)
  | sym {x y : Term Γ N} : Eval x y → Eval y x
  | trans {x y z : Term Γ N} : Eval x y → Eval y z → Eval x z
  | congr {x y : Term Γ N} {b : Term (N::Γ) N} :
      Eval x y → Fit b → Eval (b.inst x) (b.inst y)

theorem Eval.conv {x y : Term Γ N} (h : Eval x y) : Conv x y := by
  induction h with
  | beta a b => exact .beta (.inl rfl) a b
  | start a b => exact .start a b
  | step a b c => exact .step a b c
  | sym _ i => exact .symm i
  | trans _ _ i j => exact .trans i j
  | @congr x y b _ c i =>
    apply Conv.subst c
    intro t v s
    cases v with
    | zero => exact i
    | succ v => exact .var s v

private theorem one_fit : Fit (one (Γ := Γ)) := .succ .zero

private theorem lower_fit {x : Term Γ N} (a : Fit x) : Fit (lower x) :=
  .recur .zero (.var num _) a

private theorem sub_fit {x y : Term Γ N} (a : Fit x) (b : Fit y) : Fit (sub x y) :=
  .recur a (lower_fit (.var num _)) b

private theorem gate_fit {x y : Term Γ N} (a : Fit x) (b : Fit y) : Fit (gate x y) :=
  .recur .zero b.wk.wk a

private theorem update_fit {f : Term Γ R} (a : Fit f) : Fit (update f) :=
  gate_fit (.app (.inl rfl) a.wk.wk (.var num _)) (.var num _)

private theorem run_fit {f : Term Γ R} (a : Fit f) {i : Term Γ N} (b : Fit i) : Fit (run f i) :=
  .recur one_fit (update_fit a) b

theorem term_fit (c : Short Γ) (x : Expr Γ σ) : Fit (Syntax.loops.term x) := by
  induction x with
  | var v => exact .var (c v) v
  | zero => exact .zero
  | succ _ a => exact .succ a
  | app _ _ a b => exact .app (.inl rfl) a b
  | ask _ _ a b => exact .app (.inr rfl) a b
  | add _ _ a b => exact .recur a (.succ (.var num _)) b
  | lower _ a => exact lower_fit a
  | sub _ _ a b => exact sub_fit a b
  | gate _ _ a b => exact gate_fit a b
  | scan _ a => exact .lam (.inl rfl) (run_fit a.wk (.var num _))
  | bar _ a => exact .lam (.inl rfl) (sub_fit one_fit (.app (.inl rfl) a.wk (.var num _)))

private theorem add_step {x y : Term Γ N} (a : Fit x) (b : Fit y) :
    Eval (add x y.succ) (add x y).succ := by
  have e : Eval (add x y.succ) ((add x y).wk.inst y).succ :=
    .step a (.succ (.var num _)) b
  rwa [drop_wk] at e

private theorem sub_step {x y : Term Γ N} (a : Fit x) (b : Fit y) :
    Eval (sub x y.succ) (lower (sub x y)) := by
  have e : Eval (sub x y.succ) (lower ((sub x y).wk.inst y)) :=
    .step a (lower_fit (.var num _)) b
  rwa [drop_wk] at e

private theorem gate_step {x y : Term Γ N} (a : Fit x) (b : Fit y) :
    Eval (gate x.succ y) y := by
  have e : Eval (gate x.succ y) ((y.wk.wk.inst (gate x y).wk).inst x) :=
    .step .zero b.wk.wk a
  rwa [drop_wk,drop_wk] at e

private theorem scan_at {f : Term Γ R} {i : Term Γ N} (a : Fit f) (b : Fit i) :
    Eval ((scan f).app i) (run f i) := by
  have e : Eval ((scan f).app i) ((run f.wk (.var .zero)).inst i) :=
    .beta (run_fit a.wk (.var num _)) b
  have h : f.wk.subst (Subst.single i) = f := drop_wk f i
  simpa only [run,update,gate,loop,inst,subst,wk_subst,h] using! e

private theorem gate_change {x y z : Term Γ N} (a : Fit x) (e : Eval y z) :
    Eval (gate x y) (gate x z) := by
  have g : Eval ((gate x.wk (.var .zero)).inst y) ((gate x.wk (.var .zero)).inst z) :=
    .congr e (gate_fit a.wk (.var num _))
  have h : x.wk.subst (Subst.single y) = x := drop_wk x y
  have k : x.wk.subst (Subst.single z) = x := drop_wk x z
  simpa only [gate,loop,inst,subst,wk_subst,h,k] using! g

private theorem scan_step {f : Term Γ R} {i : Term Γ N} (a : Fit f) (b : Fit i) :
    Eval ((scan f).app i.succ) (gate (f.app i) ((scan f).app i)) := by
  refine .trans (scan_at a (.succ b)) ?_
  refine .trans ?_ (gate_change (.app (.inl rfl) a b) (scan_at a b).sym)
  have e : Eval (run f i.succ) (((update f).inst (run f i).wk).inst i) :=
    .step one_fit (update_fit a) b
  have h : (f.wk (τ := N)).wk.subst (Subst.single (run f i).wk) = f.wk := drop_wk f.wk _
  have k : f.wk.subst (Subst.single i) = f := drop_wk f _
  have j : (run f i).wk.subst (Subst.single i) = run f i := drop_wk _ _
  simpa only [update,gate,loop,inst,subst,wk_subst,h,k,j,Subst.single] using! e

private theorem bar_at {f : Term Γ R} {i : Term Γ N} (a : Fit f) (b : Fit i) :
    Eval ((bar f).app i) (sub one (f.app i)) := by
  have e : Eval ((bar f).app i) (sub one ((f.wk.inst i).app i)) :=
    .beta (sub_fit one_fit (.app (.inl rfl) a.wk (.var num _))) b
  rwa [drop_wk] at e

theorem compute (c : Short Γ) {x y : Expr Γ N} (d : Compute x y) :
    Eval (Syntax.loops.term x) (Syntax.loops.term y) := by
  cases d with
  | addZero _ => exact .start (term_fit c y) (.succ (.var num _))
  | addStep a b => exact add_step (term_fit c a) (term_fit c b)
  | lowerZero => exact .start .zero (.var num _)
  | lowerStep _ => exact .step .zero (.var num _) (term_fit c y)
  | subZero _ => exact .start (term_fit c y) (lower_fit (.var num _))
  | subStep a b => exact sub_step (term_fit c a) (term_fit c b)
  | gateZero a => exact .start .zero (term_fit c a).wk.wk
  | gateStep a _ => exact gate_step (term_fit c a) (term_fit c y)
  | scanZero f =>
    exact .trans (scan_at (term_fit c f) .zero)
      (.start one_fit (update_fit (term_fit c f)))
  | scanStep f i => exact scan_step (term_fit c f) (term_fit c i)
  | barAt f i => exact bar_at (term_fit c f) (term_fit c i)

end Idempotent_Ultrafilters.Higher.Lambda.Budget.Loops
