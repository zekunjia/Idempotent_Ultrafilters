module

public import Mathlib.Computability.Primrec.List

/-!
# Numerical programs with a specified number of arguments

Program identity is syntactic. Substitution has one program for every
argument of the head symbol. Recursion uses the first input as the
counter; the step receives the index, the previous answer, then the
remaining inputs in their original order.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher

inductive PRCode : ℕ → Type where
  | zero {n : ℕ} : PRCode n
  | succ : PRCode 1
  | get {n : ℕ} (i : Fin n) : PRCode n
  | comp {n m : ℕ} (f : PRCode m) (g : Fin m → PRCode n) : PRCode n
  | prec {n : ℕ} (f : PRCode n) (g : PRCode (n+2)) : PRCode (n+1)

namespace PRCode

variable {A : Type} {n m : ℕ}

/-- No uniqueness or induction on the numerical domain is built into these equations. -/
structure Model (A : Type) where
  zero : A
  succ : A → A
  run : {n : ℕ} → PRCode n → (Fin n → A) → A
  run_zero {n : ℕ} (x : Fin n → A) : run .zero x = zero
  run_succ (x : Fin 1 → A) : run .succ x = succ (x 0)
  run_get {n : ℕ} (i : Fin n) (x : Fin n → A) : run (.get i) x = x i
  run_comp {n m : ℕ} (f : PRCode m) (g : Fin m → PRCode n) (x : Fin n → A) :
    run (.comp f g) x = run f (fun i => run (g i) x)
  run_prec_zero {n : ℕ} (f : PRCode n) (g : PRCode (n+2)) (x : Fin n → A) :
    run (.prec f g) (Fin.cons zero x) = run f x
  run_prec_succ {n : ℕ} (f : PRCode n) (g : PRCode (n+2)) (i : A) (x : Fin n → A) :
    run (.prec f g) (Fin.cons (succ i) x) =
      run g (Fin.cons i (Fin.cons (run (.prec f g) (Fin.cons i x)) x))

namespace Model

variable (M : Model A)

/-- Unary expressions with arbitrary numerical parameters. -/
inductive Computed : (A → A) → Prop where
  | id : Computed (fun x => x)
  | const (a : A) : Computed (fun _ => a)
  | apply {n : ℕ} (p : PRCode n) {f : Fin n → A → A} (hf : ∀ i, Computed (f i)) :
      Computed (fun x => M.run p (fun i => f i x))

inductive Test : (A → Prop) → Prop where
  | eq {f g : A → A} (hf : M.Computed f) (hg : M.Computed g) : Test (fun x => f x = g x)
  | bot : Test (fun _ => False)
  | imp {P Q : A → Prop} (hp : Test P) (hq : Test Q) : Test (fun x => P x → Q x)
  | and {P Q : A → Prop} (hp : Test P) (hq : Test Q) : Test (fun x => P x ∧ Q x)

structure Arithmetic : Prop where
  nonzero : ∀ i, M.succ i ≠ M.zero
  injective : Function.Injective M.succ
  induct {P : A → Prop} : M.Test P → P M.zero → (∀ i, P i → P (M.succ i)) → ∀ i, P i

variable {M}

theorem Computed.eq {f g : A → A} (hf : M.Computed f) (hg : M.Computed g) :
    M.Test (fun x => f x = g x) := .eq hf hg

theorem Computed.run (p : PRCode (n+1)) (x : Fin n → A) :
    M.Computed (fun i => M.run p (Fin.cons i x)) := by
  refine Computed.apply (M := M) p
    (f := fun j i => (show Fin (n+1) → A from Fin.cons i x) j) ?_
  intro j
  cases j using Fin.cases with
  | zero => exact Computed.id
  | succ j => simp only [Fin.cons_succ]; exact .const _

theorem Arithmetic.eq_induction (h : M.Arithmetic) (p q : PRCode (n+1)) (x : Fin n → A)
    (hz : M.run p (Fin.cons M.zero x) = M.run q (Fin.cons M.zero x))
    (hs : ∀ i, M.run p (Fin.cons i x) = M.run q (Fin.cons i x) →
      M.run p (Fin.cons (M.succ i) x) = M.run q (Fin.cons (M.succ i) x)) :
    ∀ i, M.run p (Fin.cons i x) = M.run q (Fin.cons i x) :=
  h.induct (.eq (Computed.run p x) (Computed.run q x)) hz hs

end Model

/-- A fold parametrized by a numerical iterator. Only the steps denoted by
programs will need recursion equations on a nonstandard domain. -/
def interpret (z : A) (s : A → A) (fold : A → (A → A → A) → A → A) :
    {n : ℕ} → PRCode n → (Fin n → A) → A
  | _, .zero, _ => z
  | _, .succ, x => s (x 0)
  | _, .get i, x => x i
  | _, .comp f g, x => interpret z s fold f (fun i => interpret z s fold (g i) x)
  | _, .prec f g, x =>
    fold (interpret z s fold f (Fin.tail x))
      (fun i y => interpret z s fold g (Fin.cons i (Fin.cons y (Fin.tail x)))) (x 0)

def eval {n : ℕ} (p : PRCode n) (x : Fin n → ℕ) :=
  interpret 0 Nat.succ (Nat.rec (motive := fun _ => ℕ)) p x

def standard : Model ℕ where
  zero := 0
  succ := Nat.succ
  run := eval
  run_zero _ := rfl
  run_succ _ := rfl
  run_get _ _ := rfl
  run_comp _ _ _ := rfl
  run_prec_zero _ _ _ := by
    simp only [eval, interpret, Fin.tail_cons, Fin.cons_zero]
    rfl
  run_prec_succ _ _ _ _ := by simp only [eval, interpret, Fin.tail_cons, Fin.cons_zero]

theorem standard_arithmetic : standard.Arithmetic where
  nonzero := Nat.succ_ne_zero
  injective := Nat.succ_injective
  induct _ hz hs := Nat.rec hz hs

end PRCode

end Idempotent_Ultrafilters.Higher
