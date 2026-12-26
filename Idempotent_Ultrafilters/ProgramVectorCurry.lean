module

public import Idempotent_Ultrafilters.ProgramVectorLambda
public import Idempotent_Ultrafilters.LambdaBareRead

/-!
# Closed numerical symbols for intensional programs

Each input is either a pending argument or a variable already in scope.
Binding the next argument moves exactly one pending slot into scope.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

open Lambda Lambda.Henkin
open Lambda.RecOnly (arity)

variable {Γ : Ctx} {n k : ℕ}

def bindOne : (Fin (k+1) ⊕ Var Γ N) → (Fin k ⊕ Var (N::Γ) N)
  | .inl i => Fin.cases (.inr .zero) (fun j => .inl j) i
  | .inr v => .inr v.succ

def curry (p : PRCode n) : (k : ℕ) → {Γ : Ctx} →
    (Fin n → Fin k ⊕ Var Γ N) → Term Γ (arity k)
  | 0, _, r => p.term (fun i => .var (Sum.elim Fin.elim0 id (r i)))
  | k+1, _, r => (p.curry k (fun i => bindOne (r i))).lam

theorem curry_recOnly (p : PRCode n) (r : Fin n → Fin k ⊕ Var Γ N) :
    RecOnly (p.curry k r) := by
  induction k generalizing Γ with
  | zero => exact recOnly p (fun _ => .var _)
  | succ k ih => exact .curry (ih (fun i => bindOne (r i)))

def compile (p : PRCode n) : Term [] (arity n) := p.curry n Sum.inl

theorem compile_recOnly (p : PRCode n) : RecOnly p.compile := p.curry_recOnly _

theorem compile_unindexed (p : PRCode n) : p.compile.Unindexed := p.compile_recOnly.unindexed

def supply : (k : ℕ) → Term Γ (arity k) → (Fin k → Term Γ N) → Term Γ N
  | 0, t, _ => t
  | k+1, t, x => supply k (t.app (x 0)) (Fin.tail x)

def call (p : PRCode n) (x : Fin n → Term Γ N) : Term Γ N :=
  supply n (Term.inject Γ p.compile) x

theorem call_unindexed (p : PRCode n) {x : Fin n → Term Γ N} (h : ∀ i, (x i).Unindexed) :
    (p.call x).Unindexed := by
  have aux (k : ℕ) (t : Term Γ (arity k)) (ht : t.Unindexed) (y : Fin k → Term Γ N)
      (hy : ∀ i, (y i).Unindexed) : (supply k t y).Unindexed := by
    induction k with
    | zero => exact ht
    | succ k ih => exact ih (t.app (y 0)) ⟨ht,hy 0⟩ (Fin.tail y) (fun i => hy i.succ)
  exact aux n _ (p.compile_recOnly.rename (Δ := Γ) (fun v => nomatch v)).unindexed x h

variable {C : Chain .recursion}

def feed (C : Chain .recursion) : (k : ℕ) → Elem C (arity k) → (Fin k → C.Num) → C.Num
  | 0, t, _ => t
  | k+1, t, x => feed C k (apply C t (x 0)) (Fin.tail x)

private theorem bindOne_val (e : Assignment C.tower Γ) (u : Thread C.tower N)
    (x : Fin (k+1) → C.Num) (h : embed C u = x 0) (r : Fin (k+1) ⊕ Var Γ N) :
    Sum.elim (Fin.tail x) (fun v => embed C (Assignment.cons u e v)) (bindOne r) =
      Sum.elim x (fun v => embed C (e v)) r := by
  cases r with
  | inl i =>
    cases i using Fin.cases with
    | zero => exact h
    | succ j => rfl
  | inr => rfl

private theorem curry_val (p : PRCode n) (e : Assignment C.tower Γ)
    (r : Fin n → Fin k ⊕ Var Γ N) (x : Fin k → C.Num) :
    feed C k (C.val e (p.curry k r)) x =
      C.programs.run p (fun i => Sum.elim x (fun v => embed C (e v)) (r i)) := by
  induction k generalizing Γ with
  | zero =>
    erw [feed,curry,val_term]
    apply congrArg (C.programs.run p)
    funext i
    cases r i with
    | inl j => exact Fin.elim0 j
    | inr => rfl
  | succ k ih =>
    obtain ⟨u,h⟩ := embed_surjective C N (x 0)
    rw [feed,curry,← h]
    erw [Chain.val_lam]
    refine (ih (Assignment.cons u e) (fun i => bindOne (r i)) (Fin.tail x)).trans ?_
    exact congrArg (C.programs.run p) (funext fun i => bindOne_val e u x h (r i))

theorem compile_val (p : PRCode n) (x : Fin n → C.Num) :
    feed C n (C.val C.emptyAssignment p.compile) x = C.programs.run p x :=
  curry_val p C.emptyAssignment Sum.inl x

theorem val_call (p : PRCode n) (e : Assignment C.tower Γ) (x : Fin n → Term Γ N) :
    C.val e (p.call x) = C.programs.run p (fun i => C.val e (x i)) := by
  have aux (k : ℕ) (t : Term Γ (arity k)) (y : Fin k → Term Γ N) :
      C.val e (supply k t y) = feed C k (C.val e t) (fun i => C.val e (y i)) := by
    induction k with
    | zero => rfl
    | succ k ih => exact ih (t.app (y 0)) (Fin.tail y)
  rw [call,aux,Chain.val_inject,compile_val]

end Idempotent_Ultrafilters.Higher.PRCode
