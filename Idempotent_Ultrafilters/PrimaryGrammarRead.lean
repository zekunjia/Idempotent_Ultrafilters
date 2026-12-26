module

public import Idempotent_Ultrafilters.PrimaryGrammarBase
public import Idempotent_Ultrafilters.PrimaryScopeBaire

/-!
# Resolving the built-in operations into explicit declarations

The pairing operation is derived from an ordinary numerical program. The
bound in an iterator is evaluated as the counter argument of a recursively
declared symbol, not included as an extra parameter of its step.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Primary.Grammar

open Higher

variable {n r : ℕ}

def numeric : {n : ℕ} → PRCode n → Symbol r n
  | _, .zero => .define .zero
  | _, .succ => .define (.succ (.arg 0))
  | _, .get i => .define (.arg i)
  | _, .comp f g => .define (.app (numeric f) (fun i => (numeric (g i)).call))
  | _, .prec f g => .prec (numeric f) (numeric g)

theorem numeric_eval (p : PRCode n) (X : Stream) (B : Parameters r) (v : Fin n → ℕ) :
    (numeric p).eval X B v = p.eval v := by
  induction p with
  | zero | succ | get => rfl
  | comp f g ih jh =>
    change (numeric f).eval X B (fun i => (numeric (g i)).eval X B v) = _
    simp only [ih,jh]
    rfl
  | prec f g ih jh =>
    rw [numeric,Tree.eval,recursion]
    simp only [ih,jh]
    rfl

def joined (s t : Expr r n) : Expr r n :=
  .app (numeric PRCode.pair) (PRCode.v2 s t)

theorem joined_eval (s t : Expr r n) (X : Stream) (B : Parameters r) (v : Fin n → ℕ) :
    (joined s t).eval X B v = Nat.pair (s.eval X B v) (t.eval X B v) := by
  rw [joined,Tree.eval,compose,numeric_eval,← PRCode.std_pair]
  change PRCode.pair.eval _ = PRCode.pair.eval (PRCode.v2 (s.eval X B v) (t.eval X B v))
  apply congrArg PRCode.pair.eval
  funext i
  fin_cases i <;> rfl

def expand (n : ℕ) : Term → Expr 1 n
  | .zero => .zero
  | .succ t => .succ (expand n t)
  | .arg i => if e : i < n then .arg ⟨i,e⟩ else .zero
  | .input t => .input (expand n t)
  | .param t => .param 0 (expand n t)
  | .pair s t => joined (expand n s) (expand n t)
  | .iter a b t =>
    .app (.prec (.define (expand n a)) (.define (expand (n+2) b)))
      (Fin.cons (expand n t) Tree.arg)

theorem get_arg (v : Fin n → ℕ) (i : Fin n) :
    (List.ofFn v).getD i.val 0 = v i := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp),
    List.getElem_ofFn]
  rfl

theorem expand_eval (t : Term) (X : Stream) (B : Parameters 1) (v : Fin n → ℕ) :
    (expand n t).eval X B v = t.baire X (B 0) (List.ofFn v) := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih => exact congrArg Nat.succ (ih v)
  | input t ih => exact congrArg X (ih v)
  | param t ih => exact congrArg (B 0) (ih v)
  | arg i =>
    rw [expand,Term.baire]
    split
    · exact (get_arg v ⟨i,by assumption⟩).symm
    · have e : (List.ofFn v).length ≤ i := by simp; omega
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none e,Tree.eval]
  | pair s t ih jh => rw [expand,joined_eval,Term.baire,ih,jh]
  | iter a b t ih jh kh =>
    have e : (fun i => ((Fin.cons (expand n t) Tree.arg :
        Fin (n+1) → Expr 1 n) i).eval X B v) = Fin.cons ((expand n t).eval X B v) v := by
      funext i
      cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ,Tree.eval]
    rw [expand,Tree.eval,compose,e,Tree.eval,recursion]
    simp only [Fin.tail_cons,Fin.cons_zero,Tree.eval,ih,jh,kh,List.ofFn_cons,Term.baire]

/-- The interpretation at any specified arity uses the same zero default
for out-of-range variables as the list evaluator. -/
theorem relative_term (t : Term) (n : ℕ) :
    Relative 1 (n := n) (fun X B v => t.baire X (B 0) (List.ofFn v)) := by
  have e : (expand n t).eval = fun X B v => t.baire X (B 0) (List.ofFn v) := by
    funext X B v
    exact expand_eval t X B v
  exact e ▸ (expand n t).relative

end Idempotent_Ultrafilters.Primary.Grammar
