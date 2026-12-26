module

public import Idempotent_Ultrafilters.ArithSpace

/-! # Finite simple types, contexts, and typed variables -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Arith

inductive Ty where
  | N
  | arr (σ τ : Ty)
  deriving DecidableEq

export Ty (N arr)
scoped infixr:60 " ⇒ₜ " => Ty.arr

abbrev R := N ⇒ₜ N
abbrev F := R ⇒ₜ N

def Ty.deg : Ty → ℕ
  | N => 0
  | arr σ τ => max (σ.deg + 1) τ.deg

def Ty.den : Ty → Space
  | N => num
  | arr σ τ => arrow σ.den τ.den

instance {σ τ : Ty} : CoeFun (σ ⇒ₜ τ).den.carrier (fun _ => σ.den → τ.den) :=
  ⟨Map.act⟩

instance (n : ℕ) : OfNat N.den.carrier n := ⟨n⟩

@[ext] theorem Ty.ext {σ τ : Ty} {f g : (σ ⇒ₜ τ).den.carrier} (h : ∀ x, f x = g x) :
    f = g := Map.ext h

abbrev Ctx := List Ty

def ctx : Ctx → Space
  | [] => unit
  | σ :: Γ => prod (ctx Γ) σ.den

inductive Var : Ctx → Ty → Type
  | zero {Γ σ} : Var (σ :: Γ) σ
  | succ {Γ σ τ} (x : Var Γ σ) : Var (τ :: Γ) σ

def Var.interp : {Γ : Ctx} → {σ : Ty} → Var Γ σ → Map (ctx Γ) σ.den
  | _, _, .zero => Map.snd _ _
  | _, _, .succ x => x.interp.comp (Map.fst _ _)

variable {Γ : Ctx} {σ τ : Ty}

@[simp] theorem Var.zero_interp (γ : ctx Γ) (x : σ.den) :
    (Var.zero (Γ := Γ) (σ := σ)).interp (γ,x) = x := rfl

@[simp] theorem Var.succ_interp (v : Var Γ σ) (γ : ctx Γ) (y : τ.den) :
    (Var.succ (τ := τ) v).interp (γ,y) = v.interp γ := rfl

end Idempotent_Ultrafilters.Higher.Lambda
