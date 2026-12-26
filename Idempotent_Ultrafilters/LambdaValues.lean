module

public import Idempotent_Ultrafilters.LambdaLimitRules
public import Idempotent_Ultrafilters.LambdaCompleteness
public import Idempotent_Ultrafilters.LambdaQuantifiers
public import Idempotent_Ultrafilters.LambdaQuotient

/-! # Evaluation in the quotient model of a deciding chain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {rules : ArithmeticRules}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Filter

namespace Chain

variable (C : Chain rules)

abbrev Num := Elem C N

def val (e : Assignment C.tower Γ) (t : Term Γ σ) : Elem C σ := embed C (e.eval t)

def zero : C.Num := embed C ⟨fun _ => .zero,Eventually.of_forall fun _ => rfl⟩

def suc : Elem C R :=
  embed C ⟨fun _ => .lam (.succ (.var .zero)),Eventually.of_forall fun _ => rfl⟩

def succ (x : C.Num) := apply C C.suc x

def prim {f : ℕ → ℕ} (h : Primrec f) : Elem C R :=
  embed C ⟨fun _ => .prim h,Eventually.of_forall fun _ => rfl⟩

def bin {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) : Elem C (N ⇒ₜ R) :=
  embed C ⟨fun _ => .bin h,Eventually.of_forall fun _ => rfl⟩

def unary {f : ℕ → ℕ} (h : Primrec f) (x : C.Num) := apply C (C.prim h) x

def binary {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) (x y : C.Num) :=
  apply C (apply C (C.bin h) x) y

variable {C} {e : Assignment C.tower Γ}

theorem holds_equal {a b : Term Γ σ} :
    C.Holds e (Equal σ a b) ↔ C.val e a = C.val e b := by
  rw [val,val,embed_eq]
  simp only [Holds,Equal.subst]
  rfl

theorem holds_eq {a b : Term Γ N} :
    C.Holds e (.eq a b) ↔ C.val e a = C.val e b :=
  holds_equal (σ := N)

theorem val_var (v : Var Γ σ) : C.val e (.var v) = embed C (e v) := rfl

theorem val_zero : C.val e .zero = C.zero := rfl

theorem val_app (f : Term Γ (σ ⇒ₜ τ)) (x : Term Γ σ) :
    C.val e (f.app x) = apply C (C.val e f) (C.val e x) := rfl

theorem val_prim {f : ℕ → ℕ} (h : Primrec f) :
    C.val e (.prim h) = C.prim h := rfl

theorem val_bin {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) :
    C.val e (.bin h) = C.bin h := rfl

theorem val_succ (x : Term Γ N) : C.val e (.succ x) = C.succ (C.val e x) := by
  apply (embed_eq C).mpr
  exact Eventually.of_forall fun n =>
    Proof.sym (Proof.defining (.beta (.succ (.var .zero)) (x.subst (e.atStage n))))

end Chain

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
