module

public import Idempotent_Ultrafilters.SearchBudgetExpansion

/-!
# Evaluating the search combinators at numerical arguments

A head reduction may be followed by applications to unchanged arguments.
The only argument-position rewrite allowed is at numerical type. No rule
passes from a pointwise observation to equality of functions.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Budget

def Short (Γ : Ctx) := ∀ {σ : Ty}, Var Γ σ → Small σ

variable {Γ : Ctx} {σ τ υ : Ty}

theorem Short.cons {t : Ty} (h : Short Γ) (s : Small t) : Short (t::Γ) := by
  intro σ v
  cases v with
  | zero => exact s
  | succ v => exact h v

theorem Short.nil : Short [] := by intro σ v; cases v

namespace Combs

open SK Term

inductive Head {Γ : Ctx} : {σ : Ty} → Term Γ σ → Term Γ σ → Prop where
  | K {σ τ : Ty} {x : Term Γ σ} {y : Term Γ τ} :
      Fit x → Fit y → Head (((Term.K σ τ).app x).app y) x
  | S {σ τ υ : Ty} {f : Term Γ (σ ⇒ₜ τ ⇒ₜ υ)}
      {g : Term Γ (σ ⇒ₜ τ)} {x : Term Γ σ} :
      Fit f → Fit g → Fit x →
      Head ((((Term.S σ τ υ).app f).app g).app x) ((f.app x).app (g.app x))
  | recZero {a : Term Γ N} {f : Term Γ (N ⇒ₜ R)} :
      Fit a → Fit f → Head (((recConst.app a).app f).app .zero) a
  | recStep {a i : Term Γ N} {f : Term Γ (N ⇒ₜ R)} :
      Fit a → Fit f → Fit i → Head (((recConst.app a).app f).app (suc.app i))
        ((f.app i).app (((recConst.app a).app f).app i))
  | trans {σ : Ty} {x y z : Term Γ σ} : Head x y → Head y z → Head x z
  | app {σ τ : Ty} {f g : Term Γ (σ ⇒ₜ τ)} {x : Term Γ σ} :
      Head f g → Fit x → Head (f.app x) (g.app x)
  | arg {f : Term Γ R} {x y : Term Γ N} :
      Fit f → Head x y → Head (f.app x) (f.app y)

theorem Head.conv {x y : Term Γ σ} (h : Head x y) : Conv x y := by
  induction h with
  | K a b => exact .K a b
  | S a b c => exact .S a b c
  | recZero a b => exact .recZero a b
  | recStep a b c => exact .recStep a b c
  | trans _ _ i j => exact .trans i j
  | app _ a i => exact .app i (.refl a)
  | arg a i j => exact .app (.refl a) j

private theorem comp_fit {f : Term Γ (τ ⇒ₜ υ)} {g : Term Γ (σ ⇒ₜ τ)}
    (a : Fit f) (b : Fit g) : Fit (compose f g) :=
  .app (.app (.S _ _ _) (.app (.K _ _) a)) b

private theorem comp_apply {f : Term Γ (τ ⇒ₜ υ)} {g : Term Γ (σ ⇒ₜ τ)} {x : Term Γ σ}
    (a : Fit f) (b : Fit g) (c : Fit x) : Head ((compose f g).app x) (f.app (g.app x)) :=
  .trans (.S (.app (.K _ _) a) b c) (.app (.K a c) (.app b c))

private theorem one_fit : Fit (one (Γ := Γ)) := .app .suc .zero

private theorem pred_fit : Fit (pred (Γ := Γ)) := .app (.app .recConst .zero) (.K _ _)

private theorem inc_fit : Fit (inc (Γ := Γ)) := .app (.K _ _) .suc

private theorem dec_fit : Fit (dec (Γ := Γ)) := .app (.K _ _) pred_fit

private theorem reverse_fit : Fit (reverseGate (Γ := Γ)) :=
  comp_fit (.app .recConst .zero) (comp_fit (.K _ _) (.K _ _))

private theorem signal_fit : Fit (signal (Γ := Γ)) :=
  comp_fit (.app (.S _ _ _) reverse_fit) (.K _ _)

theorem term_fit (x : Expr Γ σ) : Fit (Syntax.combs.term x) := by
  induction x with
  | var v => exact .var v
  | zero => exact .zero
  | succ _ a => exact .app .suc a
  | app _ _ a b | ask _ _ a b => exact .app a b
  | add _ _ a b => exact .app (.app (.app .recConst a) inc_fit) b
  | lower _ a => exact .app pred_fit a
  | sub _ _ a b => exact .app (.app (.app .recConst a) dec_fit) b
  | gate _ _ a b => exact .app (.app signal_fit a) b
  | scan _ a => exact .app (.app .recConst one_fit) (comp_fit signal_fit a)
  | bar _ a => exact comp_fit (.app (.app .recConst one_fit) dec_fit) a

private def constant (y : Term Γ N) := (compose (K R N) (K N N)).app y

private theorem constant_fit {y : Term Γ N} (b : Fit y) : Fit (constant y) :=
  .app (comp_fit (.K _ _) (.K _ _)) b

private theorem gate_run {x y : Term Γ N} (a : Fit x) (b : Fit y) :
    Head (gate x y) (((recConst.app zero).app (constant y)).app x) := by
  refine .trans (.app (comp_apply (.app (.S _ _ _) reverse_fit) (.K _ _) a) b) ?_
  refine .trans (.S reverse_fit (.app (.K _ _) a) b) ?_
  refine .trans (.arg (.app reverse_fit b) (.K a b)) ?_
  exact .app (comp_apply (.app .recConst .zero) (comp_fit (.K _ _) (.K _ _)) b) a

private theorem gate_step {x y : Term Γ N} (a : Fit x) (b : Fit y) :
    Head (gate (suc.app x) y) y := by
  have r : Fit (((recConst.app zero).app (constant y)).app x) :=
    .app (.app (.app .recConst .zero) (constant_fit b)) a
  refine .trans (gate_run (.app .suc a) b) (.trans (.recStep .zero (constant_fit b) a) ?_)
  refine .trans (.app (.app (comp_apply (.K _ _) (.K _ _) b) a) r) ?_
  exact .trans (.app (.K (.app (.K _ _) b) a) r) (.K b r)

theorem compute {x y : Expr Γ N} (d : Compute x y) :
    Head (Syntax.combs.term x) (Syntax.combs.term y) := by
  cases d with
  | addZero _ => exact .recZero (term_fit _) inc_fit
  | addStep x y =>
    exact .trans (.recStep (term_fit x) inc_fit (term_fit y))
      (.app (.K .suc (term_fit y)) (term_fit (.add x y)))
  | lowerZero => exact .recZero .zero (.K _ _)
  | lowerStep _ =>
    exact .trans (.recStep .zero (.K _ _) (term_fit _)) (.K (term_fit _) (term_fit (.lower y)))
  | subZero _ => exact .recZero (term_fit _) dec_fit
  | subStep x y =>
    exact .trans (.recStep (term_fit x) dec_fit (term_fit y))
      (.app (.K pred_fit (term_fit y)) (term_fit (.sub x y)))
  | gateZero y =>
    exact .trans (gate_run .zero (term_fit y)) (.recZero .zero (constant_fit (term_fit y)))
  | gateStep x _ => exact gate_step (term_fit x) (term_fit _)
  | scanZero f => exact .recZero one_fit (comp_fit signal_fit (term_fit f))
  | scanStep f i =>
    exact .trans (.recStep one_fit (comp_fit signal_fit (term_fit f)) (term_fit i))
      (.app (comp_apply signal_fit (term_fit f) (term_fit i)) (term_fit (.app (.scan f) i)))
  | barAt f i =>
    exact comp_apply (.app (.app .recConst one_fit) dec_fit) (term_fit f) (term_fit i)

end Combs

end Idempotent_Ultrafilters.Higher.Lambda.Budget
