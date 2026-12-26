module

public import Idempotent_Ultrafilters.FcQuotient
public import Idempotent_Ultrafilters.FcCompleteness

/-! # Interpreting combinator terms and primitive constants -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain

variable {rules : ArithmeticRules}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Filter Ty

variable (C : Chain rules)

abbrev Num := Elem C N

def val (e : Assignment C.tower Γ) (t : Term Γ σ) : Elem C σ := embed C (e.eval t)

def emptyAssignment : Assignment C.tower [] := fun v => nomatch v

def numeral (n : ℕ) : C.Num := C.val C.emptyAssignment (.num n)
abbrev zero : C.Num := C.numeral 0

def prim {f : ℕ → ℕ} (hf : Primrec f) : Elem C R := C.val C.emptyAssignment (un f hf)
def bin {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) : Elem C (low 2) :=
  C.val C.emptyAssignment (Fc.bin f hf)

def unary {f : ℕ → ℕ} (hf : Primrec f) (x : C.Num) := apply C 0 N (C.prim hf) x
def binary {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) (x y : C.Num) :=
  apply C 0 N (apply C 0 R (C.bin hf) x) y

def succ (x : C.Num) := C.unary Primrec.succ x

variable {C} {e : Assignment C.tower Γ}

theorem holds_eq {x y : Term Γ σ} : C.Holds e (.eq x y) ↔ C.val e x = C.val e y :=
  (embed_eq C (x := e.eval x) (y := e.eval y)).symm

theorem val_var (v : Var Γ σ) : C.val e (.var v) = embed C (e v) := rfl

theorem val_num (n) : C.val e (.num n) = C.numeral n := rfl

theorem val_app (n : ℕ) (t : Ty) (f : Term Γ (arr n t)) (x : Term Γ (low n)) :
    C.val e (.app n t f x) = apply C n t (C.val e f) (C.val e x) := rfl

theorem val_un {f : ℕ → ℕ} (hf : Primrec f) : C.val e (un f hf) = C.prim hf := rfl

theorem val_bin {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) : C.val e (Fc.bin f hf) = C.bin hf := rfl

theorem val_succ (x : Term Γ N) : C.val e x.succ = C.succ (C.val e x) := rfl

theorem val_wk (x : Term Γ τ) (a : Thread C.tower σ) :
    C.val (Assignment.cons a e) x.wk = C.val e x := by
  apply (embed_eq C).mpr
  refine Eventually.of_forall fun n => ?_
  change C.At n (.eq (x.wk.subst (Assignment.atStage (Assignment.cons a e) n))
    (x.subst (e.atStage n)))
  rw [Term.wk,Term.subst_subst]
  exact .refl _

end Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain
