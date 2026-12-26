module

public import Idempotent_Ultrafilters.LambdaSuffix
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Eventually coherent terms along an increasing tower of contexts

A term may first become available at a positive stage. Finite initial
segments are irrelevant, and a single cutoff suffices for all variables
of any one assignment.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

open Filter

structure Tower where
  ctx : ℕ → Ctx
  inc : ∀ {i j : ℕ}, i ≤ j → Suffix (ctx i) (ctx j)

structure Thread (A : Tower) (t : Ty) where
  val : ∀ n, Term (A.ctx n) t
  stable : ∀ᶠ n in atTop, (val n).subst (A.inc (Nat.le_succ n)).sub = val (n+1)

variable {A : Tower} {Γ : Ctx} {σ : Ty} {n m k : ℕ}

theorem Tower.inc_trans (A : Tower) (h : n ≤ m) (g : m ≤ k) :
    (A.inc h).trans (A.inc g) = A.inc (h.trans g) :=
  Subsingleton.elim _ _

theorem Tower.inc_refl (A : Tower) (n : ℕ) : A.inc (le_refl n) = .refl :=
  Subsingleton.elim _ _

def filler : (t : Ty) → {Γ : Ctx} → Term Γ t
  | .N, _ => .zero
  | .arr _ t, _ => .lam (filler t)

def Tower.extend (A : Tower) {n : ℕ} (x : Term (A.ctx n) σ) : Thread A σ where
  val m := if h : n ≤ m then x.subst (A.inc h).sub else filler σ
  stable := by
    filter_upwards [eventually_ge_atTop n] with m h
    rw [dite_eq_left h,dite_eq_left (h.trans (Nat.le_succ m)),Suffix.term_trans,inc_trans]

theorem Tower.extend_val (A : Tower) {n m : ℕ} (x : Term (A.ctx n) σ) (h : n ≤ m) :
    (A.extend x).val m = x.subst (A.inc h).sub :=
  dite_eq_left h

@[simp] theorem Tower.extend_self (A : Tower) {n : ℕ} (x : Term (A.ctx n) σ) :
    (A.extend x).val n = x := by
  rw [extend_val _ x le_rfl,inc_refl]
  simp [Suffix.sub]

theorem Thread.stable_from (a : Thread A σ) :
    ∀ᶠ n in atTop, ∀ (m : ℕ) (h : n ≤ m), (a.val n).subst (A.inc h).sub = a.val m := by
  obtain ⟨k,step⟩ := eventually_atTop.1 a.stable
  filter_upwards [eventually_ge_atTop k] with n hn m h
  induction m, h using Nat.le_induction with
  | base =>
    rw [Tower.inc_refl]
    simp [Suffix.sub]
  | succ m h ih =>
    rw [← A.inc_trans h (Nat.le_succ m),← Suffix.term_trans,ih]
    exact step m (hn.trans h)

abbrev Assignment (A : Tower) (Γ : Ctx) := ∀ {σ : Ty}, Var Γ σ → Thread A σ

def Assignment.atStage (e : Assignment A Γ) (n : ℕ) : Subst Γ (A.ctx n) :=
  fun v => (e v).val n

theorem Assignment.stable (e : Assignment A Γ) :
    ∀ᶠ n in atTop, ∀ (m : ℕ) (h : n ≤ m), ∀ {σ} (v : Var Γ σ),
      ((e v).val n).subst (A.inc h).sub = (e v).val m := by
  induction Γ with
  | nil =>
    exact Eventually.of_forall fun _ _ _ _ v => nomatch v
  | cons τ Δ ih =>
    let tail : Assignment A Δ := fun v => e v.succ
    filter_upwards [(e .zero).stable_from,ih tail] with n first rest m h σ v
    cases v with
    | zero => exact first m h
    | succ v => exact rest m h v

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
