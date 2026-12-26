module

public import Idempotent_Ultrafilters.FcSuffix
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Coherent combinator terms in an increasing tower of contexts

The combinator language has no general abstraction operation. A default
term is needed only for extending a stage term backwards across the
irrelevant initial segment of a thread.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

open Filter Ty

structure Tower where
  ctx : ℕ → Ctx
  inc : ∀ {i j : ℕ}, i ≤ j → Suffix (ctx i) (ctx j)

structure Thread (A : Tower) (t : Ty) where
  val : ∀ n, Term (A.ctx n) t
  stable : ∀ᶠ n in atTop, (val n).subst (A.inc (Nat.le_succ n)).sub = val (n+1)

class Ground (t : Ty) where
  defaultTerm : ∀ Γ : Ctx, Term Γ t

instance (k : ℕ) : Ground (low k) where
  defaultTerm _ := match k with
    | 0 => .num 0
    | n+1 => .prim n (fun _ => 0) (Primrec.const 0)

/-- In particular the type F admits the constant zero functional. -/
instance (n k : ℕ) : Ground (high 0 n (low k)) where
  defaultTerm Γ := .app k (arr (n+1) (low k)) (.K k (n+1)) (Ground.defaultTerm Γ)

instance : Ground F := inferInstanceAs (Ground (high 0 0 N))

variable {A : Tower} {Γ : Ctx} {σ : Ty} {n m k : ℕ}

theorem Tower.inc_trans (A : Tower) (h : n ≤ m) (g : m ≤ k) :
    (A.inc h).trans (A.inc g) = A.inc (h.trans g) :=
  Subsingleton.elim _ _

theorem Tower.inc_refl (A : Tower) (n : ℕ) : A.inc (le_refl n) = .refl :=
  Subsingleton.elim _ _

def Tower.extend (A : Tower) [Ground σ] {n : ℕ} (x : Term (A.ctx n) σ) : Thread A σ where
  val m := if h : n ≤ m then x.subst (A.inc h).sub else Ground.defaultTerm (A.ctx m)
  stable := by
    filter_upwards [eventually_ge_atTop n] with m h
    rw [dite_eq_left h,dite_eq_left (h.trans (Nat.le_succ m)),Suffix.term_trans,inc_trans]

theorem Tower.extend_val (A : Tower) [Ground σ] {n m : ℕ} (x : Term (A.ctx n) σ) (h : n ≤ m) :
    (A.extend x).val m = x.subst (A.inc h).sub :=
  dite_eq_left h

@[simp] theorem Tower.extend_self (A : Tower) [Ground σ] {n : ℕ} (x : Term (A.ctx n) σ) :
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

def Assignment.atStage (e : Assignment A Γ) (n : ℕ) : Sub Γ (A.ctx n) :=
  fun v => (e v).val n

theorem Assignment.stable (e : Assignment A Γ) :
    ∀ᶠ n in atTop, ∀ (m : ℕ) (h : n ≤ m), ∀ {σ} (v : Var Γ σ),
      ((e v).val n).subst (A.inc h).sub = (e v).val m := by
  induction Γ with
  | nil => exact Eventually.of_forall fun _ _ _ _ v => nomatch v
  | cons τ Δ ih =>
    let tail : Assignment A Δ := fun v => e v.there
    filter_upwards [(e .here).stable_from,ih tail] with n first rest m h σ v
    cases v with
    | here => exact first m h
    | there v => exact rest m h v

end Idempotent_Ultrafilters.Higher.Fc.Henkin
