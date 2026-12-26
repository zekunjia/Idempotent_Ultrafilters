module

public import Idempotent_Ultrafilters.Prefix

/-!
# Primitive recursion with an input and a real parameter

A numerical term reads an input bit stream, a single parameter stream and a list
of number variables. New number variables are placed at the head. The recursion
constructor binds the predecessor and the previous value in its step. There is
deliberately no constructor for a membership test against an ultrafilter.
-/

@[expose] public section

open Filter Topology

namespace Idempotent_Ultrafilters.Primary

inductive Term where
  | zero
  | succ (t : Term)
  | arg (i : ℕ)
  | input (t : Term)
  | param (t : Term)
  | pair (s t : Term)
  | iter (base step bound : Term)

namespace Term

/-- Read input membership with the numerical zero convention. -/
def digit (b : Bool) : ℕ := if b then 0 else 1

def eval : Term → (ℕ → Bool) → (ℕ → ℕ) → List ℕ → ℕ
  | zero, _, _, _ => 0
  | succ t, x, B, v => eval t x B v + 1
  | arg i, _, _, v => v.getD i 0
  | input t, x, B, v => digit (x (eval t x B v))
  | param t, x, B, v => B (eval t x B v)
  | pair s t, x, B, v => Nat.pair (eval s x B v) (eval t x B v)
  | iter base step bound, x, B, v =>
    Nat.rec (motive := fun _ => ℕ) (eval base x B v)
      (fun i y => eval step x B (i :: y :: v)) (eval bound x B v)

/-- Substituting a locally constant natural number into a continuous family. -/
theorem continuous_index {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    {g : α → ℕ} {f : α → ℕ → β}
    (hg : Continuous g) (hf : ∀ n, Continuous fun x => f x n) :
    Continuous fun x => f x (g x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ContinuousAt.congr_of_eventuallyEq (hf (g x)).continuousAt
  have hx : ∀ᶠ y in 𝓝 x, g y = g x := by
    apply tendsto_pure.mp
    rw [← nhds_discrete ℕ]
    exact hg.continuousAt
  exact hx.mono fun y hy => congrArg (f y) hy

theorem continuous_eval (t : Term) (B : ℕ → ℕ) (v : List ℕ) :
    Continuous fun x => t.eval x B v := by
  induction t generalizing v with
  | zero => exact continuous_const
  | arg => exact continuous_const
  | succ t ih =>
    exact (continuous_of_discreteTopology (f := Nat.succ)).comp (ih v)
  | param t ih => exact (continuous_of_discreteTopology (f := B)).comp (ih v)
  | input t ih =>
    refine continuous_index (f := fun x n => digit (x n)) (ih v) fun n => ?_
    exact (continuous_of_discreteTopology (f := digit)).comp (continuous_apply n)
  | pair s t hs ht =>
    exact (continuous_of_discreteTopology (f := fun p : ℕ × ℕ => Nat.pair p.1 p.2)).comp
      ((hs v).prodMk (ht v))
  | iter base step bound hb hs hn =>
    let f (x : ℕ → Bool) (k : ℕ) := Nat.rec (motive := fun _ => ℕ) (base.eval x B v)
      (fun i y => step.eval x B (i :: y :: v)) k
    refine continuous_index (f := f) (hn v) ?_
    intro n
    induction n with
    | zero => exact hb v
    | succ i ih =>
      exact continuous_index (f := fun x y => step.eval x B (i :: y :: v)) ih
        fun y => hs (i :: y :: v)

/-- The output bit places the coordinate before the other numerical arguments. -/
def query (t : Term) (x : ℕ → Bool) (B : ℕ → ℕ) (v : List ℕ) (m : ℕ) : Bool :=
  decide (t.eval x B (m :: v) = 0)

theorem continuous_query (t : Term) (B : ℕ → ℕ) (v : List ℕ) :
    Continuous fun x => t.query x B v := by
  apply continuous_pi
  intro m
  exact (continuous_of_discreteTopology (f := fun n : ℕ => decide (n = 0))).comp
    (t.continuous_eval B (m :: v))

/-- A length-sensitive encoding of a tuple of numerical arguments. -/
def key : List ℕ → ℕ
  | [] => 0
  | i :: v => Nat.pair i (key v) + 1

theorem key_injective : Function.Injective key := by
  intro v w
  induction v generalizing w with
  | nil => cases w <;> simp [key]
  | cons i v ih =>
    cases w with
    | nil => simp [key]
    | cons j w =>
      simp only [key, Nat.succ.injEq, Nat.pair_eq_pair]
      rintro ⟨rfl, h⟩
      rw [ih h]

/-- Read a fixed number of arguments beginning at a given slot. -/
def pack : ℕ → ℕ → Term
  | 0, _ => zero
  | r+1, d => succ (pair (arg d) (pack r (d+1)))

theorem eval_pack (x : ℕ → Bool) (B : ℕ → ℕ) (u v : List ℕ) :
    (pack v.length u.length).eval x B (u ++ v) = key v := by
  induction v generalizing u with
  | nil => rfl
  | cons i v ih =>
    have h := ih (u ++ [i])
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at h
    simp only [List.length_cons, pack, eval, key, h, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (le_refl u.length), Nat.sub_self]
    rfl

def pattern (x : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.pair (pattern x n) (digit (x n))

theorem agree_of_pattern {x y : ℕ → Bool} {n : ℕ}
    (h : pattern x n = pattern y n) : ∀ i < n, x i = y i := by
  induction n with
  | zero => exact fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    simp only [pattern, Nat.pair_eq_pair] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · have he := h.2
      cases hx : x i <;> cases hy : y i <;> simp_all [digit]
    · exact ih h.1 _ hlt

private theorem eval_fold (t : Term) (x : ℕ → Bool) (B : ℕ → ℕ) (v : List ℕ) :
    (iter zero (pair (arg 1) (input (arg 0))) t).eval x B v =
      pattern x (t.eval x B v) := by
  rw [eval]
  induction t.eval x B v with
  | zero => rfl
  | succ n ih =>
    rw [pattern, ← ih]
    rfl

/-- A single numerical template for all arrays with a given number of indices.
Slot zero stores the read bound; further slots tabulate values on finite patterns. -/
def lookup (r : ℕ) : Term :=
  let entry := pair (arg 0) (pack r 1)
  let bound := param (pair zero entry)
  let code := iter zero (pair (arg 1) (input (arg 0))) bound
  param (pair (succ code) entry)

theorem lookup_eval (x : ℕ → Bool) (B : ℕ → ℕ) (v : List ℕ) (m : ℕ) :
    (lookup v.length).eval x B (m :: v) =
      B (Nat.pair (pattern x (B (Nat.pair 0 (Nat.pair m (key v)))) + 1)
        (Nat.pair m (key v))) := by
  have h : (pack v.length 1).eval x B (m :: v) = key v := eval_pack x B [m] v
  unfold lookup
  rw [eval, eval, eval, eval_fold]
  simp only [eval, h]
  rfl

/-- All continuous arrays admit a single parameter coding their finite
read bounds and truth tables, even when the bounds vary with both indices
and output coordinate. The numerical term itself depends only on arity. -/
theorem code_array (F : List ℕ → (ℕ → Bool) → ℕ → Bool) (hf : ∀ v, Continuous (F v)) :
    ∃ B : ℕ → ℕ, ∀ v : List ℕ, ∀ x, (lookup v.length).query x B v = F v x := by
  classical
  choose L hl using fun v m => continuous_bit_bound (continuous_pi_iff.mp (hf v) m)
  let tab (v : List ℕ) (m k : ℕ) :=
    if ∃ y, pattern y (L v m) = k ∧ F v y m = true then 0 else 1
  let B (n : ℕ) :=
    let v := Function.invFun key n.unpair.2.unpair.2
    let m := n.unpair.2.unpair.1
    match n.unpair.1 with
    | 0 => L v m
    | k+1 => tab v m k
  refine ⟨B, ?_⟩
  intro v x
  funext m
  apply Bool.eq_iff_iff.mpr
  simp only [query, decide_eq_true_eq, lookup_eval, B, Nat.unpair_pair,
    Function.leftInverse_invFun key_injective v]
  by_cases h : F v x m = true
  · have he : ∃ y, pattern y (L v m) = pattern x (L v m) ∧ F v y m = true :=
      ⟨x, rfl, h⟩
    simp [tab, Function.leftInverse_invFun key_injective v, he, h]
  · have hn : ¬ ∃ y, pattern y (L v m) = pattern x (L v m) ∧ F v y m = true := by
      rintro ⟨y, hy, hy'⟩
      exact h ((hl v m x y (agree_of_pattern hy.symm)).trans hy')
    simp [tab, Function.leftInverse_invFun key_injective v, hn, h]

end Term

end Idempotent_Ultrafilters.Primary
