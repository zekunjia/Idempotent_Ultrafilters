module

public import Idempotent_Ultrafilters.NumericalFrame

/-! # Universal arithmetic on numerical frames -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {C : Frame indexed} {Γ Δ Θ : Ctx} {σ τ : Ty}

variable (C : Frame indexed)

theorem succ_injective : Function.Injective C.succ := by
  cases indexed with
  | false => exact fun x y => (C.localRules rfl).injective x y C.zero C.zero
  | true =>
    have l : Function.LeftInverse (C.unary Primrec.pred) C.succ := fun x =>
      C.arith (.prim Primrec.pred (.succ (.var 0))) (.var 0) (fun _ => rfl) (fun _ => x)
    exact l.injective

def numeral (n : ℕ) := C.calc (fun _ => C.zero) (Pure.num n)

@[simp] theorem numeral_zero : C.numeral 0 = C.zero := rfl

theorem numeral_succ (n : ℕ) : C.numeral (n+1) = C.succ (C.numeral n) := rfl

theorem calc_num (x : ℕ → C.Num) (n : ℕ) : C.calc x (Pure.num n) = C.numeral n := by
  induction n with
  | zero => rfl
  | succ i ih => exact congrArg C.succ ih

theorem unary_succ (x : C.Num) : C.unary Primrec.succ x = C.succ x := by
  cases indexed with
  | false => exact (C.localRules rfl).unarySucc x C.zero C.zero C.zero
  | true =>
    exact C.arith (.prim Primrec.succ (.var 0)) (.succ (.var 0)) (fun _ => rfl) (fun _ => x)

variable (C : Frame)

theorem unary_numeral {f : ℕ → ℕ} (hf : Primrec f) (n : ℕ) :
    C.unary hf (C.numeral n) = C.numeral (f n) :=
  C.arith (.prim hf (.num n)) (.num (f n)) (fun _ => by simp [Pure.val]) (fun _ => C.zero)

theorem binary_numeral {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) (m n : ℕ) :
    C.binary hf (C.numeral m) (C.numeral n) = C.numeral (f m n) :=
  C.arith (.bin hf (.num m) (.num n)) (.num (f m n))
    (fun _ => by simp [Pure.val]) (fun _ => C.zero)

theorem unary_const (n : ℕ) (x : C.Num) :
    C.unary (Primrec.const n) x = C.numeral n :=
  (C.arith (.prim (Primrec.const n) (.var 0)) (.num n)
    (fun _ => by simp [Pure.val]) (fun _ => x)).trans (C.calc_num _ _)

theorem unary_id (x : C.Num) : C.unary Primrec.id x = x :=
  C.arith (.prim Primrec.id (.var 0)) (.var 0) (fun _ => rfl) (fun _ => x)

theorem unary_comp {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) (x : C.Num) :
    C.unary (hf.comp hg) x = C.unary hf (C.unary hg x) :=
  C.arith (.prim (hf.comp hg) (.var 0)) (.prim hf (.prim hg (.var 0)))
    (fun _ => rfl) (fun _ => x)

theorem unary_comp₂ {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}
    (hf : Primrec f) (hg : Primrec₂ g) (x y : C.Num) :
    C.binary (hf.comp₂ hg) x y = C.unary hf (C.binary hg x y) :=
  C.arith (.bin (hf.comp₂ hg) (.var 0) (.var 1)) (.prim hf (.bin hg (.var 0) (.var 1)))
    (fun _ => rfl) (fun i => if i = 0 then x else y)

theorem binary_comp {f : ℕ → ℕ → ℕ} {g k : ℕ → ℕ}
    (hf : Primrec₂ f) (hg : Primrec g) (hk : Primrec k) (x : C.Num) :
    C.unary (hf.comp hg hk) x = C.binary hf (C.unary hg x) (C.unary hk x) :=
  C.arith (.prim (hf.comp hg hk) (.var 0)) (.bin hf (.prim hg (.var 0)) (.prim hk (.var 0)))
    (fun _ => rfl) (fun _ => x)

theorem binary_comp₂ {f g k : ℕ → ℕ → ℕ}
    (hf : Primrec₂ f) (hg : Primrec₂ g) (hk : Primrec₂ k) (x y : C.Num) :
    C.binary (hf.comp₂ hg hk) x y = C.binary hf (C.binary hg x y) (C.binary hk x y) :=
  C.arith (.bin (hf.comp₂ hg hk) (.var 0) (.var 1))
    (.bin hf (.bin hg (.var 0) (.var 1)) (.bin hk (.var 0) (.var 1)))
    (fun _ => rfl) (fun i => if i = 0 then x else y)

/-- Transfer after identifying any collection of variables. -/
theorem arith_rename (p q : Pure) (f : ℕ → ℕ)
    (h : ∀ x, p.val (x ∘ f) = q.val (x ∘ f)) (x : ℕ → C.Num) :
    C.calc (x ∘ f) p = C.calc (x ∘ f) q := by
  let r := fun i => Pure.var (f i)
  have eval (t : Pure) (u : ℕ → ℕ) : (t.subst r).val u = t.val (u ∘ f) := by
    induction t <;> simp only [r,Pure.subst,Pure.val,Function.comp_apply, *]
  have lift (t : Pure) : C.calc x (t.subst r) = C.calc (x ∘ f) t := by
    induction t <;> simp only [r,Pure.subst,Carrier.calc,Function.comp_apply, *]
  rw [← lift,← lift]
  exact C.arith _ _ (fun u => by rw [eval,eval,h]) x

theorem arith1 (p q : Pure) (h : ∀ a : ℕ, p.val (fun _ => a) = q.val (fun _ => a))
    (x : C.Num) : C.calc (fun _ => x) p = C.calc (fun _ => x) q :=
  C.arith_rename p q (fun _ => 0) (fun u => h (u 0)) (fun _ => x)

def args2 {α : Type} (x y : α) (i : ℕ) := if i = 0 then x else y

def args3 {α : Type} (x y z : α) (i : ℕ) :=
  if i = 0 then x else if i = 1 then y else z

theorem arith2 (p q : Pure)
    (h : ∀ a b : ℕ, p.val (args2 a b) = q.val (args2 a b)) (x y : C.Num) :
    C.calc (args2 x y) p = C.calc (args2 x y) q := by
  have comp {α : Type} (u : ℕ → α) :
      u ∘ args2 0 1 = args2 (u 0) (u 1) := by
    funext i
    simp only [args2,Function.comp_apply,apply_ite u]
  have e := C.arith_rename p q (args2 0 1) (fun u => by rw [comp,h]) (args2 x y)
  rw [comp] at e
  exact e

theorem arith3 (p q : Pure)
    (h : ∀ a b c : ℕ, p.val (args3 a b c) = q.val (args3 a b c)) (x y z : C.Num) :
    C.calc (args3 x y z) p = C.calc (args3 x y z) q := by
  have comp {α : Type} (u : ℕ → α) :
      u ∘ args3 0 1 2 = args3 (u 0) (u 1) (u 2) := by
    funext i
    simp only [args3,Function.comp_apply,apply_ite u]
  have e := C.arith_rename p q (args3 0 1 2) (fun u => by rw [comp,h]) (args3 x y z)
  rw [comp] at e
  exact e

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
