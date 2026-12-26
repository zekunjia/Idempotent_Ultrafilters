module

public import Idempotent_Ultrafilters.FcSyntax
public import Idempotent_Ultrafilters.LambdaType

/-!
# Exact degree bounds for the combinatory language

The type of a combinator is measured before supplying any arguments.
In particular, a distribution instance of degree at most two can
distribute only a number and its second argument must be number-valued.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Degree

open scoped Lambda
open Ty

/-- Prepend a finite sequence of numerical arguments. -/
def prepend (t : Lambda.Ty) : ℕ → Lambda.Ty
  | 0 => t
  | k+1 => Lambda.N ⇒ₜ prepend t k

abbrev numeric := prepend Lambda.N

/-- Interpret the arity notation as simple types. -/
def embed : Ty → Lambda.Ty
  | .low k => numeric k
  | .high k n t => prepend (numeric (n+1) ⇒ₜ embed t) k

theorem embed_arr (n : ℕ) (t : Ty) :
    embed (arr n t) = (numeric n ⇒ₜ embed t) := by
  cases n <;> cases t <;> rfl

private def arity : Lambda.Ty → ℕ
  | .N => 0
  | .arr _ b => arity b + 1

private def recover : Lambda.Ty → Ty
  | .N => N
  | .arr a b => arr (arity a) (recover b)

private theorem recover_numeric (k : ℕ) :
    arity (numeric k) = k ∧ recover (numeric k) = low k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    change arity (numeric k) + 1 = k + 1 ∧ arr 0 (recover (numeric k)) = low (k+1)
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem embed_injective : Function.Injective embed := by
  apply Function.LeftInverse.injective (g := recover)
  intro t
  induction t with
  | low k => exact (recover_numeric k).2
  | high k n t ih =>
    induction k with
    | zero =>
      change arr (arity (numeric (n+1))) (recover (embed t)) = high 0 n t
      rw [(recover_numeric _).1,ih]
      rfl
    | succ k h =>
      change arr 0 (recover (embed (high k n t))) = high (k+1) n t
      rw [h]
      rfl

theorem numeric_bound (k : ℕ) : (numeric k).deg ≤ 1 := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact max_le (le_refl 1) ih

theorem deg_zero {a : Lambda.Ty} : a.deg = 0 ↔ a = Lambda.N := by
  cases a <;> simp [Lambda.Ty.deg]

theorem numeric_iff (a : Lambda.Ty) : a.deg ≤ 1 ↔ ∃ k, a = numeric k := by
  refine ⟨?_,fun ⟨k,e⟩ => e.symm ▸ numeric_bound k⟩
  induction a with
  | N => exact fun _ => ⟨0,rfl⟩
  | arr a b _ ih =>
    intro h
    rw [Lambda.Ty.deg] at h
    obtain ⟨k,rfl⟩ := ih (by omega)
    obtain rfl := deg_zero.mp (show a.deg = 0 by omega)
    exact ⟨k+1,rfl⟩

theorem embed_bound (t : Ty) : (embed t).deg ≤ 2 := by
  induction t with
  | low k => exact (numeric_bound k).trans (by decide)
  | high k n t ih =>
    induction k with
    | zero => exact max_le (Nat.succ_le_succ (numeric_bound (n+1))) ih
    | succ k h => exact max_le (show 1 ≤ 2 by decide) h

theorem embed_iff (a : Lambda.Ty) : a.deg ≤ 2 ↔ ∃ t, embed t = a := by
  refine ⟨?_,fun ⟨t,e⟩ => e ▸ embed_bound t⟩
  induction a with
  | N => exact fun _ => ⟨N,rfl⟩
  | arr a b _ ih =>
    intro h
    rw [Lambda.Ty.deg] at h
    obtain ⟨k,rfl⟩ := (numeric_iff a).mp (by omega)
    obtain ⟨t,rfl⟩ := ih (by omega)
    exact ⟨arr k t,embed_arr k t⟩

def kType (a b : Lambda.Ty) := a ⇒ₜ b ⇒ₜ a
def sType (a b c : Lambda.Ty) := (a ⇒ₜ b ⇒ₜ c) ⇒ₜ (a ⇒ₜ b) ⇒ₜ a ⇒ₜ c

theorem k_iff (a b : Lambda.Ty) :
    (kType a b).deg ≤ 2 ↔ a.deg ≤ 1 ∧ b.deg ≤ 1 := by
  simp only [kType,Lambda.Ty.deg]
  omega

theorem s_iff (a b c : Lambda.Ty) :
    (sType a b c).deg ≤ 2 ↔ a = Lambda.N ∧ b = Lambda.N ∧ c.deg ≤ 1 := by
  simp only [sType,Lambda.Ty.deg,← deg_zero]
  omega

def signature {Γ : Ctx} {t : Ty} (_ : Term Γ t) := embed t

theorem k_signature (r s : ℕ) :
    signature (Term.K (Γ := []) r s) = kType (numeric r) (numeric s) := by
  unfold signature
  rw [embed_arr,embed_arr]
  rfl

theorem s_signature (k : ℕ) :
    signature (Term.S (Γ := []) k) = sType Lambda.N Lambda.N (numeric k) := by
  unfold signature
  rw [embed_arr,embed_arr]
  rfl

theorem k_exact (a b : Lambda.Ty) :
    (kType a b).deg ≤ 2 ↔ ∃ r s, signature (Term.K (Γ := []) r s) = kType a b := by
  refine ⟨fun h => ?_,fun ⟨_,_,e⟩ => e ▸ embed_bound _⟩
  obtain ⟨ha,hb⟩ := (k_iff a b).mp h
  obtain ⟨r,rfl⟩ := (numeric_iff a).mp ha
  obtain ⟨s,rfl⟩ := (numeric_iff b).mp hb
  exact ⟨r,s,k_signature r s⟩

theorem s_exact (a b c : Lambda.Ty) :
    (sType a b c).deg ≤ 2 ↔ ∃ k, signature (Term.S (Γ := []) k) = sType a b c := by
  refine ⟨fun h => ?_,fun ⟨_,e⟩ => e ▸ embed_bound _⟩
  obtain ⟨rfl,rfl,hc⟩ := (s_iff a b c).mp h
  obtain ⟨k,rfl⟩ := (numeric_iff c).mp hc
  exact ⟨k,s_signature k⟩

end Idempotent_Ultrafilters.Higher.Fc.Degree
