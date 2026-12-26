module

public import Idempotent_Ultrafilters.FcProgramNames
public import Idempotent_Ultrafilters.FcPureLift

/-! # The numerical defining schemes, in syntax and in models -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Programs

open Ty Henkin
open PRCode (Vocabulary)
variable {Γ : Ctx} {n m : ℕ} {A B : Type} {V : Vocabulary}

noncomputable section

/-- The numerical operations before any equations have been imposed. -/
structure Ops (A : Type) where
  zero : A
  succ : A → A
  app : {n : ℕ} → PRCode n → (Fin n → A) → A
  unary : {f : ℕ → ℕ} → Primrec f → A → A
  binary : {f : ℕ → ℕ → ℕ} → Primrec₂ f → A → A → A

def terms (Γ : Ctx) : Ops (Term Γ N) where
  zero := .num 0
  succ := Term.succ
  app := run
  unary p := (un _ p).atNum
  binary p := (bin _ p).two

def natOps : Ops ℕ where
  zero := 0
  succ := Nat.succ
  app := PRCode.standard.run
  unary := fun {f} _ => f
  binary := fun {f} _ => f

def consume (C : Chain .elementary) :
    {n : ℕ} → Elem C (low (n+1)) → (Fin n → C.Num) → C.Num
  | 0,f,_ => apply C 0 N f C.zero
  | k+1,f,x => consume C (apply C 0 (low (k+1)) f (x 0)) (Fin.tail x)

def ops (C : Chain .elementary) : Ops C.Num where
  zero := C.zero
  succ := C.succ
  app p := consume C (C.val C.emptyAssignment (name p))
  unary := C.unary
  binary := C.binary

theorem val_feed (C : Chain .elementary) (e : Assignment C.tower Γ)
    (f : Term Γ (low (n+1))) (x : Fin n → Term Γ N) : C.val e (feed f x) =
    consume C (C.val e f) (fun i => C.val e (x i)) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [feed,ih]; rfl

theorem val_run (C : Chain .elementary) (e : Assignment C.tower Γ)
    (p : PRCode n) (x : Fin n → Term Γ N) :
    C.val e (run p x) = (ops C).app p (fun i => C.val e (x i)) := by
  rw [run,val_feed]; rfl

structure Maps (U : Ops A) (W : Ops B) (f : A → B) : Prop where
  zero : f U.zero = W.zero
  succ : ∀ x, f (U.succ x) = W.succ (f x)
  app : ∀ {n} (p : PRCode n) x, f (U.app p x) = W.app p (fun i => f (x i))
  unary : ∀ {g} (p : Primrec g) x, f (U.unary p x) = W.unary p (f x)
  binary : ∀ {g} (p : Primrec₂ g) x y, f (U.binary p x y) = W.binary p (f x) (f y)

theorem eval_maps (e : Env Γ) : Maps (terms Γ) natOps (Term.eval e) where
  zero := rfl
  succ _ := rfl
  app := eval_run e
  unary _ _ := rfl
  binary _ _ _ := rfl

theorem val_maps (C : Chain .elementary) (e : Assignment C.tower Γ) :
    Maps (terms Γ) (ops C) (C.val e) where
  zero := rfl
  succ _ := rfl
  app := val_run C e
  unary _ _ := rfl
  binary _ _ _ := rfl

inductive Rule : ℕ → Type where
  | zero (n : ℕ) : Rule n
  | succ : Rule 1
  | get {n : ℕ} (i : Fin n) : Rule n
  | comp {m n : ℕ} (p : PRCode m) (g : Fin m → PRCode n) : Rule n
  | start {n : ℕ} (p : PRCode n) (g : PRCode (n+2)) : Rule n
  | step {n : ℕ} (p : PRCode n) (g : PRCode (n+2)) : Rule (n+1)
  | unary {f : ℕ → ℕ} (hf : Primrec f) : Rule 1
  | binary {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) : Rule 2

def lhs (U : Ops A) : {n : ℕ} → Rule n → (Fin n → A) → A
  | _, .zero _,x => U.app .zero x
  | _, .succ,x => U.app .succ x
  | _, .get i,x => U.app (.get i) x
  | _, .comp p g,x => U.app (.comp p g) x
  | _, .start p g,x => U.app (.prec p g) (Fin.cons U.zero x)
  | _, .step p g,x => U.app (.prec p g) (Fin.cons (U.succ (x 0)) (Fin.tail x))
  | _, .unary h,x => U.unary h (x 0)
  | _, .binary h,x => U.binary h (x 0) (x 1)

def rhs (V : Vocabulary) (U : Ops A) : {n : ℕ} → Rule n → (Fin n → A) → A
  | _, .zero _,_ => U.zero
  | _, .succ,x => U.succ (x 0)
  | _, .get i,x => x i
  | _, .comp p g,x => U.app p (fun j => U.app (g j) x)
  | _, .start p _,x => U.app p x
  | _, .step p g,x => U.app g (Fin.cons (x 0) (Fin.cons (U.app (.prec p g) x) (Fin.tail x)))
  | _, .unary h,x => U.app (V.oneCode h) (PRCode.v1 (x 0))
  | _, .binary h,x => U.app (V.twoCode h) (PRCode.v2 (x 0) (x 1))

private theorem map_cons (f : A → B) (a : A) (x : Fin n → A) :
    (fun i => f ((Fin.cons a x : Fin (n+1) → A) i)) = Fin.cons (f a) (fun i => f (x i)) := by
  funext i
  cases i using Fin.cases <;> simp

private theorem map_nil (f : A → B) :
    (fun i : Fin 0 => f (Fin.elim0 i)) = Fin.elim0 := funext fun i => nomatch i

variable {U : Ops A} {W : Ops B} {f : A → B}

theorem Maps.lhs (h : Maps U W f) (r : Rule n) (x : Fin n → A) :
    f (Programs.lhs U r x) = Programs.lhs W r (fun i => f (x i)) := by
  cases r <;> simp only [Programs.lhs,h.app,h.unary,h.binary,h.zero,h.succ,map_cons]
  rfl

theorem Maps.rhs (h : Maps U W f) (V : Vocabulary) (r : Rule n) (x : Fin n → A) :
    f (Programs.rhs V U r x) = Programs.rhs V W r (fun i => f (x i)) := by
  cases r <;> simp only [Programs.rhs,h.app,h.zero,h.succ,PRCode.v1,PRCode.v2,map_cons,map_nil]
  rfl

theorem standard_rule (V : Vocabulary) (r : Rule n) (x : Fin n → ℕ) :
    lhs natOps r x = rhs V natOps r x := by
  cases r with
  | start p g => exact PRCode.standard.run_prec_zero p g x
  | step p g =>
    have a := PRCode.standard.run_prec_succ p g (x 0) (Fin.tail x)
    rw [Fin.cons_self_tail] at a
    exact a
  | unary hf => exact (congrFun (V.std_unary hf) (x 0)).symm
  | binary hf => exact (congrFun (congrFun (V.std_binary hf) (x 0)) (x 1)).symm
  | _ => rfl

def Valid (V : Vocabulary) (U : Ops A) := ∀ {n} (r : Rule n) (x : Fin n → A),
    lhs U r x = rhs V U r x

def Valid.model (d : Valid V U) : PRCode.Model A where
  zero := U.zero
  succ := U.succ
  run := U.app
  run_zero x := d (.zero _) x
  run_succ x := d .succ x
  run_get i x := d (.get i) x
  run_comp f g x := d (.comp f g) x
  run_prec_zero f g x := d (.start f g) x
  run_prec_succ f g i x := by
    have a := d (.step f g) (Fin.cons i x)
    simpa only [lhs,rhs,Fin.tail_cons,Fin.cons_zero] using a

theorem Valid.implements {C : Chain .elementary} (d : Valid V (ops C)) :
    V.Implements C.carrier d.model where
  zero := rfl
  succ := rfl
  unary p := funext fun i => d (.unary p) (PRCode.v1 i)
  binary p := funext fun i => funext fun j => d (.binary p) (PRCode.v2 i j)

end
end Idempotent_Ultrafilters.Higher.Fc.Programs
