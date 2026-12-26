module

public import Idempotent_Ultrafilters.LambdaType
public import Idempotent_Ultrafilters.ArithOperations

/-!
# Typed abstraction and numerical recursion in arithmetic spaces

Terms are intrinsically scoped and typed. Their interpretations are
structure-preserving maps at every finite type. In particular the
combinators need no special closure assumptions.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Arith

inductive Term : Ctx → Ty → Type
  | var {Γ σ} (v : Var Γ σ) : Term Γ σ
  | app {Γ σ τ} (f : Term Γ (σ ⇒ₜ τ)) (x : Term Γ σ) : Term Γ τ
  | lam {Γ σ τ} (body : Term (σ :: Γ) τ) : Term Γ (σ ⇒ₜ τ)
  | zero {Γ} : Term Γ N
  | succ {Γ} (n : Term Γ N) : Term Γ N
  | prim {Γ} {f : ℕ → ℕ} (hf : Primrec f) : Term Γ R
  | bin {Γ} {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) : Term Γ (N ⇒ₜ R)
  | recursor {Γ} (a : Term Γ N) (f : Term Γ (N ⇒ₜ R)) (n : Term Γ N) : Term Γ N

namespace Term

def interp : {Γ : Ctx} → {σ : Ty} → Term Γ σ → Map (ctx Γ) σ.den
  | _, _, .var v => v.interp
  | _, _, .app f x => Map.app f.interp x.interp
  | _, _, .lam t => Map.curry t.interp
  | Γ, _, .zero => Map.const (ctx Γ) (Y := num) 0
  | _, _, .succ n => (Map.prim Primrec.succ).comp n.interp
  | Γ, _, .prim hf => Map.const (ctx Γ) (Y := arrow num num) (Map.prim hf)
  | Γ, _, .bin hf => Map.const (ctx Γ) (Y := arrow num (arrow num num)) (Map.binary hf)
  | _, _, .recursor a f n => Map.recursion a.interp f.interp n.interp

variable {Γ : Ctx} {σ τ υ : Ty}

@[simp] theorem interp_var (v : Var Γ σ) (γ : ctx Γ) : (var v).interp γ = v.interp γ := rfl

@[simp] theorem interp_app (f : Term Γ (σ ⇒ₜ τ)) (x : Term Γ σ) (γ : ctx Γ) :
    (f.app x).interp γ = f.interp γ (x.interp γ) := rfl

@[simp] theorem interp_lam (b : Term (σ :: Γ) τ) (γ : ctx Γ) (x : σ.den) :
    (lam b).interp γ x = b.interp (γ,x) := rfl

@[simp] theorem interp_zero (γ : ctx Γ) : (zero (Γ := Γ)).interp γ = 0 := rfl

@[simp] theorem interp_succ (n : Term Γ N) (γ : ctx Γ) :
    n.succ.interp γ = Nat.succ (n.interp γ) := rfl

@[simp] theorem interp_prim {f : ℕ → ℕ} (hf : Primrec f) (γ : ctx Γ) (n : ℕ) :
    (prim hf).interp γ n = f n := rfl

@[simp] theorem interp_bin {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) (γ : ctx Γ) (m n : ℕ) :
    (bin hf).interp γ m n = f m n := rfl

theorem interp_recursor (a : Term Γ N) (f : Term Γ (N ⇒ₜ R)) (n : Term Γ N) (γ : ctx Γ) :
    (recursor a f n).interp γ =
      Nat.rec (motive := fun _ => ℕ) (a.interp γ) (fun i k => f.interp γ i k) (n.interp γ) := rfl

@[simp] theorem rec_zero (a : Term Γ N) (f : Term Γ (N ⇒ₜ R)) (γ : ctx Γ) :
    (recursor a f zero).interp γ = a.interp γ := rfl

@[simp] theorem rec_succ (a : Term Γ N) (f : Term Γ (N ⇒ₜ R)) (n : Term Γ N) (γ : ctx Γ) :
    (recursor a f n.succ).interp γ =
      f.interp γ (n.interp γ) ((recursor a f n).interp γ) := rfl

def K (σ τ : Ty) : Term Γ (σ ⇒ₜ τ ⇒ₜ σ) :=
  .lam (.lam (.var (.succ .zero)))

def S (σ τ υ : Ty) : Term Γ ((σ ⇒ₜ τ ⇒ₜ υ) ⇒ₜ (σ ⇒ₜ τ) ⇒ₜ σ ⇒ₜ υ) :=
  .lam (.lam (.lam (.app (.app (.var (.succ (.succ .zero))) (.var .zero))
    (.app (.var (.succ .zero)) (.var .zero)))))

@[simp] theorem interp_K (γ : ctx Γ) (x : σ.den) (y : τ.den) :
    (K σ τ).interp γ x y = x := rfl

@[simp] theorem interp_S (γ : ctx Γ) (f : (σ ⇒ₜ τ ⇒ₜ υ).den) (g : (σ ⇒ₜ τ).den)
    (x : σ.den) : (S σ τ υ).interp γ f g x = f x (g x) := rfl

end Term

end Idempotent_Ultrafilters.Higher.Lambda
