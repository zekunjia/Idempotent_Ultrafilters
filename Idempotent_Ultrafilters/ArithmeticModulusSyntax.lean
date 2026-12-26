module

public import Idempotent_Ultrafilters.LambdaCompileStandard

/-!
# Counting oracle occurrences and evaluating at unrestricted inputs

A position in a context is counted from its most recent binder.
The full interpretation below allows arbitrary numerical oracles, even
when they are not elements of the arithmetic-real model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Modulus

variable {Γ : Ctx} {σ : Ty}

def slot : {Γ : Ctx} → {σ : Ty} → Var Γ σ → ℕ
  | _, _, .zero => 0
  | _, _, .succ v => slot v + 1

def uses : {Γ : Ctx} → {σ : Ty} → Term Γ σ → ℕ → ℕ
  | _, _, .var v, i => if slot v = i then 1 else 0
  | _, _, .app f x, i => uses x i + uses f i
  | _, _, .lam p, i => uses p (i+1)
  | _, _, .zero, _ => 0
  | _, _, .succ t, i => uses t i
  | _, _, .prim _, _ | _, _, .bin _, _ => 0
  | _, _, .recursor a f n, i => uses n i + uses f i + uses a i

def count : {Γ : Ctx} → Form Γ → ℕ → ℕ
  | _, .eq x y, i => uses y i + uses x i
  | _, .and p q, i | _, .imp p q, i => count q i + count p i
  | _, .bot, _ => 0
  | _, .all _ p, i | _, .ex _ p, i => count p (i+1)

def Full : Ty → Type
  | N => ℕ
  | .arr s t => Full s → Full t

abbrev Env (Γ : Ctx) := ∀ {σ}, Var Γ σ → Full σ

def cons (γ : Env Γ) (a : Full σ) : Env (σ::Γ)
  | _, .zero => a
  | _, .succ v => γ v

def eval : {Γ : Ctx} → {σ : Ty} → Term Γ σ → Env Γ → Full σ
  | _, _, .var v, γ => γ v
  | _, _, .app f x, γ => (eval f γ : Full _ → Full _) (eval x γ)
  | _, _, .lam p, γ => fun a => eval p (cons γ a)
  | _, _, .zero, _ => Nat.zero
  | _, _, .succ t, γ => Nat.succ (eval t γ)
  | _, _, .prim (f := f) _, _ => f
  | _, _, .bin (f := f) _, _ => f
  | _, _, .recursor a f n, γ => Nat.rec (motive := fun _ => ℕ) (eval a γ)
      (eval f γ) (eval n γ)

def holds : {Γ : Ctx} → Form Γ → Env Γ → Prop
  | _, .eq x y, γ => eval x γ = eval y γ
  | _, .bot, _ => False
  | _, .imp p q, γ => holds p γ → holds q γ
  | _, .and p q, γ => holds p γ ∧ holds q γ
  | _, .all σ p, γ => ∀ x : Full σ, holds p (cons γ x)
  | _, .ex σ p, γ => ∃ x : Full σ, holds p (cons γ x)

/-- An arithmetic term can use the same numerical and functional
parameters in either interpretation. -/
structure Agrees (γ : Env Γ) (e : ctx Γ) : Prop where
  num : ∀ v : Var Γ N, γ v = v.interp e
  real : ∀ v : Var Γ R, ∀ i, (γ v : ℕ → ℕ) i = v.interp e i

variable {γ : Env Γ} {e : ctx Γ}

theorem Agrees.value (h : Agrees γ e) {t : Term Γ N} (a : ArTerm t) :
    eval t γ = t.interp e := by
  induction a with
  | var v => exact h.num v
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih
  | @prim f _ _ _ ih => exact congrArg f ih
  | @bin f _ _ _ _ _ ih jh => exact congrArg₂ f ih jh
  | @read v t _ ih => exact (h.real v _).trans (congrArg (fun i => v.interp e i) ih)

theorem Agrees.matrix (h : Agrees γ e) {p : Form Γ} (d : QF p) (a : Arithmetic p) :
    holds p γ ↔ p.holds e := by
  induction d with
  | eq x y =>
    cases a with
    | eq l r => rw [holds,h.value l,h.value r]; exact Iff.rfl
  | bot => exact Iff.rfl
  | imp _ _ ih jh =>
    cases a with
    | imp l r => exact imp_congr (ih l) (jh r)
  | and _ _ ih jh =>
    cases a with
    | and l r => exact and_congr (ih l) (jh r)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Modulus
