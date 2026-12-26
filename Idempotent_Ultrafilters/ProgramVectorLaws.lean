module

public import Idempotent_Ultrafilters.ProgramVectorCurry
public import Idempotent_Ultrafilters.LambdaCompleteness

/-!
# Defining equations for closed program symbols

The arguments can be arbitrary terms, including ones with free variables.
Completeness for the recursion-only calculus is applied to equations
holding in every deciding chain, not only on standard numbers.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

open Lambda Lambda.Henkin

variable {Γ : Ctx} {n m : ℕ}

private theorem valid {a b : Term Γ N}
    (h : ∀ (C : Chain .recursion) (e : Assignment C.tower Γ), C.val e a = C.val e b) :
    Bare [] (.eq a b) := by
  apply (allLogic .recursion).complete
  exact fun C e _ => Chain.holds_eq.mpr (h C e)

private theorem input_cons {C : Chain .recursion} (e : Assignment C.tower Γ)
    (i : Term Γ N) (x : Fin n → Term Γ N) :
    (fun j => C.val e ((show Fin (n+1) → Term Γ N from Fin.cons i x) j)) =
      Fin.cons (C.val e i) (fun j => C.val e (x j)) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ k => simp only [Fin.cons_succ]

theorem call_inline (p : PRCode n) (x : Fin n → Term Γ N) :
    Bare [] (.eq (p.call x) (p.term x)) :=
  valid fun _ e => (p.val_call e x).trans (p.val_term e x).symm

theorem call_zero (x : Fin n → Term Γ N) :
    Bare [] (.eq (zero.call x) .zero) :=
  call_inline zero x

theorem call_succ (x : Fin 1 → Term Γ N) :
    Bare [] (.eq (succ.call x) (x 0).succ) :=
  call_inline succ x

theorem call_get (i : Fin n) (x : Fin n → Term Γ N) :
    Bare [] (.eq ((get i).call x) (x i)) :=
  call_inline (get i) x

theorem call_comp (f : PRCode m) (g : Fin m → PRCode n) (x : Fin n → Term Γ N) :
    Bare [] (.eq ((f.comp g).call x) (f.call (fun i => (g i).call x))) := by
  apply valid
  intro C e
  rw [val_call, val_call, C.programs.run_comp]
  exact congrArg (C.programs.run f) (funext fun i => ((g i).val_call e x).symm)

theorem call_prec_zero (f : PRCode n) (g : PRCode (n+2)) (x : Fin n → Term Γ N) :
    Bare [] (.eq ((f.prec g).call (Fin.cons .zero x)) (f.call x)) := by
  apply valid
  intro C e
  rw [val_call, val_call, input_cons]
  exact C.programs.run_prec_zero f g _

theorem call_prec_succ (f : PRCode n) (g : PRCode (n+2)) (i : Term Γ N) (x : Fin n → Term Γ N) :
    Bare [] (.eq ((f.prec g).call (Fin.cons i.succ x))
      (g.call (Fin.cons i (Fin.cons ((f.prec g).call (Fin.cons i x)) x)))) := by
  apply valid
  intro C e
  have clauses := C.programs.run_prec_succ f g (C.val e i) (fun j => C.val e (x j))
  refine ((f.prec g).val_call e _).trans (Eq.trans ?_ (Eq.trans clauses
    (Eq.trans ?_ (g.val_call e _).symm)))
  · apply congrArg (C.programs.run (f.prec g))
    rw [input_cons, Chain.val_succ]
    rfl
  · apply congrArg (C.programs.run g)
    rw [input_cons, input_cons, val_call, input_cons]

end Idempotent_Ultrafilters.Higher.PRCode
