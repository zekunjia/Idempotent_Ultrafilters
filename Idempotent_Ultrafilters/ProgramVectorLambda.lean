module

public import Idempotent_Ultrafilters.ProgramVectorChain
public import Idempotent_Ultrafilters.LambdaRecursive
public import Idempotent_Ultrafilters.LambdaRecursiveExpand

/-! # Inlining vector programs into the numerical recursion fragment -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

open Lambda Lambda.Henkin

variable {Γ : Ctx} {n : ℕ}

def locals (x : Fin (n+1) → Term Γ N) : Fin (n+2) → Term (N::N::Γ) N :=
  Fin.cons (.var (.succ .zero)) (Fin.cons (.var .zero) fun i => (x i.succ).wk.wk)

/-- Substitution and composition introduce no application nodes. -/
def term : {n : ℕ} → {Γ : Ctx} → PRCode n → (Fin n → Term Γ N) → Term Γ N
  | _, _, .zero, _ => .zero
  | _, _, .succ, x => (x 0).succ
  | _, _, .get i, x => x i
  | _, _, .comp f g, x => f.term (fun i => (g i).term x)
  | _, _, .prec f g, x => .recursor (f.term (Fin.tail x)) (g.term (locals x)).lam.lam (x 0)

theorem recOnly (p : PRCode n) {x : Fin n → Term Γ N} (h : ∀ i, RecOnly (x i)) :
    RecOnly (p.term x) := by
  induction p generalizing Γ with
  | zero => exact .zero
  | succ => exact .succ (h 0)
  | get i => exact h i
  | comp f g ih jh => exact ih (fun i => jh i h)
  | prec f g ih jh =>
    refine .recursion (ih (fun i => h i.succ)) (jh (x := locals x) ?_) (h 0)
    intro i
    cases i using Fin.cases with
    | zero => exact .var _
    | succ j =>
      cases j using Fin.cases with
      | zero => exact .var _
      | succ i =>
        simp only [locals, Fin.cons_succ]
        exact ((h i.succ).rename Var.succ).rename Var.succ

variable {C : Chain .recursion}

private theorem locals_val (e : Assignment C.tower Γ) (x : Fin (n+1) → Term Γ N)
    (i y : Thread C.tower N) :
    (fun j => C.val (Assignment.cons y (Assignment.cons i e)) (locals x j)) =
      Fin.cons (embed C i) (Fin.cons (embed C y) (fun j => C.val e (x j.succ))) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [locals, Fin.cons_succ]
      rw [Chain.val_wk (σ := N),Chain.val_wk (σ := N)]

/-- The compiled term denotes exactly the chosen program, including at
nonstandard inputs. This argument uses the two abstraction equations,
not any identity between functions on the standard natural numbers. -/
theorem val_term (p : PRCode n) (e : Assignment C.tower Γ) (x : Fin n → Term Γ N) :
    C.val e (p.term x) = C.programs.run p (fun i => C.val e (x i)) := by
  induction p generalizing Γ with
  | zero => rfl
  | succ => exact Chain.val_succ _
  | get i => rfl
  | comp f g ih jh =>
    rw [term,ih, C.programs.run_comp]
    exact congrArg (C.programs.run f) (funext fun i => jh i e x)
  | prec f g ih jh =>
    have step : C.val e (g.term (locals x)).lam.lam =
        C.tab (fun i => C.tab (fun y => C.programs.run g
          (Fin.cons i (Fin.cons y (fun j => C.val e (x j.succ)))))) := by
      symm
      apply Chain.tab_eq
      intro i
      obtain ⟨i,rfl⟩ := embed_surjective C N i
      rw [Chain.val_lam]
      symm
      apply Chain.tab_eq
      intro y
      obtain ⟨y,rfl⟩ := embed_surjective C N y
      rw [Chain.val_lam, jh, locals_val]
    rw [term,Chain.val_recursor,ih,step]
    rfl

end Idempotent_Ultrafilters.Higher.PRCode
