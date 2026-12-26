module

public import Idempotent_Ultrafilters.LambdaRename
public import Mathlib.Computability.Primrec.List

/-!
# Representing primitive recursive functions by numerical recursion

The representing terms have numerical variables, zero, successor, and the
numerical recursor with two bound variables. Numerical abstraction curries a
term over the variables that have not yet been supplied. There are no
primitive function symbols, tuple operations or application nodes in this
fragment.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

inductive RecOnly : {Γ : Ctx} → {σ : Ty} → Term Γ σ → Prop
  | var {Γ} (v : Var Γ N) : RecOnly (.var v)
  | zero {Γ} : RecOnly (.zero (Γ := Γ))
  | succ {Γ} {x : Term Γ N} : RecOnly x → RecOnly x.succ
  | recursion {Γ} {a n : Term Γ N} {b : Term (N::N::Γ) N} :
      RecOnly a → RecOnly b → RecOnly n → RecOnly (.recursor a b.lam.lam n)
  | curry {Γ σ} {x : Term (N::Γ) σ} : RecOnly x → RecOnly x.lam

namespace RecOnly

variable {Γ Δ : Ctx} {σ : Ty} {n : ℕ}

def value (x : Term Γ N) (γ : ctx Γ) : ℕ := x.interp γ

private def push (γ : ctx Γ) (i : ℕ) : ctx (N::Γ) := (γ,i)

private theorem value_wk (x : Term Γ N) (γ : ctx Γ) (i : ℕ) :
    value (x.wk (τ := N)) (push γ i) = value x γ :=
  x.interp_wk (τ := N) γ i

private theorem value_rec (x z : Term Γ N) (b : Term (N::N::Γ) N) (γ : ctx Γ) :
    value (.recursor x b.lam.lam z) γ =
      Nat.rec (motive := fun _ => ℕ) (value x γ)
        (fun i y => value b (push (push γ i) y)) (value z γ) := rfl

theorem rename {x : Term Γ σ} (h : RecOnly x) (ρ : Ren Γ Δ) : RecOnly (x.rename ρ) := by
  induction h generalizing Δ with
  | var v => exact .var (ρ v)
  | zero => exact .zero
  | succ _ ih => exact .succ (ih ρ)
  | recursion _ _ _ ih jh kh =>
    exact .recursion (ih ρ) (jh (Ren.lift (Ren.lift ρ))) (kh ρ)
  | curry _ ih => exact .curry (ih (Ren.lift ρ))

private def stepArgs (x : Fin (n+1) → Term Γ N) : Fin (n+2) → Term (N::N::Γ) N :=
  Fin.cons (.var (.succ .zero)) (Fin.cons (.var .zero) fun i => (x i.succ).wk.wk)

private theorem stepArgs_ok {x : Fin (n+1) → Term Γ N} (h : ∀ i, RecOnly (x i)) :
    ∀ i, RecOnly (stepArgs x i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact .var _
  | succ i =>
    cases i using Fin.cases with
    | zero => exact .var _
    | succ j =>
      simp only [stepArgs, Fin.cons_succ]
      exact ((h _).rename Var.succ).rename Var.succ

open List.Vector in
private theorem stepArgs_val (x : Fin (n+1) → Term Γ N) (γ : ctx Γ) (j y : ℕ) :
    ofFn (fun i => value (stepArgs x i) (push (push γ j) y)) =
      j ::ᵥ y ::ᵥ ofFn (fun i : Fin n => value (x i.succ) γ) := by
  ext i
  rw [get_ofFn]
  cases i using Fin.cases with
  | zero => rw [get_cons_zero]; rfl
  | succ i =>
    rw [get_cons_succ]
    cases i using Fin.cases with
    | zero => rw [get_cons_zero]; rfl
    | succ i =>
      simp only [get_cons_succ, get_ofFn, stepArgs, Fin.cons_succ, value_wk]

/-- Substitution of a finite tuple of numerical expressions into a primitive
recursive function requires only numerical recursion. -/
theorem compose {f : List.Vector ℕ n → ℕ} (h : Nat.Primrec' f)
    (x : Fin n → Term Γ N) (hx : ∀ i, RecOnly (x i)) :
    ∃ t : Term Γ N, RecOnly t ∧
      ∀ γ : ctx Γ, value t γ = f (List.Vector.ofFn fun i => value (x i) γ) := by
  induction h generalizing Γ with
  | zero => exact ⟨.zero, .zero, fun _ => rfl⟩
  | succ =>
    refine ⟨_, .succ (hx 0), fun γ => ?_⟩
    simp only [List.Vector.head_ofFn]
    rfl
  | get i => exact ⟨_, hx i, fun γ => (List.Vector.get_ofFn (fun j => value (x j) γ) i).symm⟩
  | comp g _ _ ih jh =>
    choose t ht et using fun i => jh i x hx
    obtain ⟨u, hu, eu⟩ := ih t ht
    refine ⟨u, hu, fun γ => ?_⟩
    simp only [eu, et]
  | @prec n f g _ _ ih jh =>
    obtain ⟨a, ha, ea⟩ := ih (fun i => x i.succ) (fun i => hx i.succ)
    obtain ⟨b, hb, eb⟩ := jh (stepArgs x) (stepArgs_ok hx)
    refine ⟨_, .recursion ha hb (hx 0), fun γ => ?_⟩
    simp only [value_rec, List.Vector.head_ofFn,
      List.Vector.tail_ofFn, ea, eb, stepArgs_val]

/-- The type of a curried numerical function of a given arity. -/
def arity : ℕ → Ty
  | 0 => N
  | k+1 => N ⇒ₜ arity k

/-- Feed arguments from left to right, starting with the head of the vector. -/
def feed : (k : ℕ) → (arity k).den → List.Vector ℕ k → ℕ
  | 0, a, _ => a
  | k+1, f, v => feed k (Arith.Map.act f v.head) v.tail

private def extend : ℕ → Ctx → Ctx
  | 0, Γ => Γ
  | k+1, Γ => extend k (N::Γ)

private def env : (k : ℕ) → {Γ : Ctx} → ctx Γ → List.Vector ℕ k → ctx (extend k Γ)
  | 0, _, γ, _ => γ
  | k+1, _, γ, v => env k (push γ v.head) v.tail

private def older : (k : ℕ) → {Γ : Ctx} → Var Γ N → Var (extend k Γ) N
  | 0, _, x => x
  | k+1, _, x => older k x.succ

private theorem older_val (v : List.Vector ℕ n) (γ : ctx Γ) (x : Var Γ N) :
    value (.var (older n x)) (env n γ v) = value (.var x) γ := by
  induction n generalizing Γ with
  | zero => rfl
  | succ n ih => exact ih v.tail (push γ v.head) x.succ

private def slot : (k : ℕ) → {Γ : Ctx} → Fin k → Var (extend k Γ) N
  | 0, _, i => Fin.elim0 i
  | k+1, Γ, i => Fin.cases (older k .zero) (slot k (Γ := N::Γ)) i

private theorem slot_val (v : List.Vector ℕ n) (γ : ctx Γ) (i : Fin n) :
    value (.var (slot n (Γ := Γ) i)) (env n γ v) = v.get i := by
  induction n generalizing Γ with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [List.Vector.get_zero]
      exact older_val v.tail (push γ v.head) .zero
    | succ i =>
      rw [← List.Vector.get_tail_succ]
      exact ih v.tail (push γ v.head) i

private def bind : (k : ℕ) → {Γ : Ctx} → Term (extend k Γ) N → Term Γ (arity k)
  | 0, _, t => t
  | k+1, Γ, t => (bind k (Γ := N::Γ) t).lam

private theorem bind_ok {x : Term (extend n Γ) N} (h : RecOnly x) :
    RecOnly (bind n (Γ := Γ) x) := by
  induction n generalizing Γ with
  | zero => exact h
  | succ k ih => exact .curry (ih (Γ := N::Γ) h)

private theorem bind_val (x : Term (extend n Γ) N) (v : List.Vector ℕ n) (γ : ctx Γ) :
    feed n ((bind n (Γ := Γ) x).interp γ) v = value x (env n γ v) := by
  induction n generalizing Γ with
  | zero => rfl
  | succ n ih => exact ih x v.tail (push γ v.head)

theorem represent_in (Γ : Ctx) {f : List.Vector ℕ n → ℕ} (hf : Primrec f) :
    ∃ t : Term Γ (arity n), RecOnly t ∧
      ∀ (γ : ctx Γ) (v : List.Vector ℕ n), feed n (t.interp γ) v = f v := by
  obtain ⟨x, hx, ex⟩ := compose (Nat.Primrec'.of_prim hf)
    (fun i => .var (slot n (Γ := Γ) i)) (fun _ => .var _)
  refine ⟨_, bind_ok (Γ := Γ) (n := n) hx, fun γ v => ?_⟩
  rw [bind_val, ex]
  simp only [slot_val, List.Vector.ofFn_get]

/-- The numerical recursor suffices for primitive recursive functions of
every finite arity, with no free variables. -/
theorem represent {f : List.Vector ℕ n → ℕ} (hf : Primrec f) :
    ∃ t : Term [] (arity n), RecOnly t ∧
      ∀ v : List.Vector ℕ n, feed n (t.interp ()) v = f v := by
  obtain ⟨t, ht, et⟩ := represent_in [] hf
  exact ⟨t, ht, et ()⟩

open List.Vector in
theorem unary (Γ : Ctx) {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ t : Term Γ R, RecOnly t ∧ ∀ (γ : ctx Γ) (i : ℕ), t.interp γ i = f i := by
  obtain ⟨t, ht, et⟩ := represent_in Γ (Nat.Primrec'.prim_iff₁.mpr hf).to_prim
  exact ⟨t, ht, fun γ i => et γ (i ::ᵥ nil)⟩

open List.Vector in
theorem binary (Γ : Ctx) {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    ∃ t : Term Γ (N ⇒ₜ R), RecOnly t ∧
      ∀ (γ : ctx Γ) (i j : ℕ), t.interp γ i j = f i j := by
  obtain ⟨t, ht, et⟩ := represent_in Γ (Nat.Primrec'.prim_iff₂.mpr hf).to_prim
  exact ⟨t, ht, fun γ i j => et γ (i ::ᵥ j ::ᵥ nil)⟩

end RecOnly

end Idempotent_Ultrafilters.Higher.Lambda
