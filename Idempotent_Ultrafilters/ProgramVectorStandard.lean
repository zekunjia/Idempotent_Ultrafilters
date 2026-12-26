module

public import Idempotent_Ultrafilters.ProgramVectorLaws
public import Idempotent_Ultrafilters.LambdaSound

/-! # Standard interpretation of the concrete numerical programs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

open Lambda
open Lambda.RecOnly (value arity)
open List.Vector

variable {Γ : Ctx} {n : ℕ}

private theorem locals_interp (x : Fin (n+1) → Term Γ N) (v : ctx Γ) (i y : ℕ) :
    (fun j => value (locals x j) ((v,i),y)) =
      Fin.cons i (Fin.cons y (fun j => value (x j.succ) v)) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [locals, Fin.cons_succ]
      exact (((x j.succ).wk (τ := N)).interp_wk (τ := N) (v,i) y).trans
        ((x j.succ).interp_wk (τ := N) v i)

theorem term_interp (p : PRCode n) (x : Fin n → Term Γ N) (v : ctx Γ) :
    value (p.term x) v = p.eval (fun i => value (x i) v) := by
  induction p generalizing Γ with
  | zero => rfl
  | succ => rfl
  | get => rfl
  | comp f g ih jh =>
    rw [term,ih]
    exact congrArg f.eval (funext fun i => jh i x v)
  | prec f g ih jh =>
    change Nat.rec (motive := fun _ => ℕ) (value (f.term (Fin.tail x)) v)
      (fun i y => value (g.term (locals x)) ((v,i),y)) (value (x 0) v) = _
    have body : (fun i y : ℕ => value (g.term (locals x)) ((v,i),y)) =
        fun i y => g.eval (Fin.cons i (Fin.cons y (fun j => value (x j.succ) v))) := by
      funext i y
      exact (jh (locals x) ((v,i),y)).trans (congrArg g.eval (locals_interp x v i y))
    rw [ih,body]
    rfl

theorem call_interp (p : PRCode n) (x : Fin n → Term Γ N) (v : ctx Γ) :
    value (p.call x) v = p.eval (fun i => value (x i) v) :=
  Eq.trans ((p.call_inline x).sound v (by intro q h; cases h)) (p.term_interp x v)

private def numeral : ℕ → Term [] N
  | 0 => .zero
  | k+1 => (numeral k).succ

private theorem numeral_value (i : ℕ) : value (numeral i) () = i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Nat.succ ih

theorem compile_interp (p : PRCode n) (x : Fin n → ℕ) :
    RecOnly.feed n (p.compile.interp ()) (ofFn x) = p.eval x := by
  have aux (k : ℕ) (t : Term [] (arity k)) (y : Fin k → Term [] N) :
      value (supply k t y) () = RecOnly.feed k (t.interp ()) (ofFn fun i => value (y i) ()) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [supply,ih, RecOnly.feed, head_ofFn, tail_ofFn]
      rfl
  have h := p.call_interp (fun i => numeral (x i)) ()
  have t : (Term.inject [] p.compile).interp () = p.compile.interp () :=
    p.compile.interp_rename (Δ := []) (fun v => nomatch v) () () (fun v => nomatch v)
  rw [call,aux,t] at h
  simpa only [numeral_value] using h

end Idempotent_Ultrafilters.Higher.PRCode
