module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace Idempotent_Ultrafilters

open Filter

def Free (U : Ultrafilter ℕ) : Prop := ∀ n : ℕ, {n} ∉ U

def Idempotent (U : Ultrafilter ℕ) : Prop :=
  ∀ A : Set ℕ, A ∈ U ↔ {n | {m | m + n ∈ A} ∈ U} ∈ U

def Product (V W : Ultrafilter ℕ) (R : Set (ℕ × ℕ)) : Prop :=
  {i | {j | (i,j) ∈ R} ∈ W} ∈ V

def PPoint (U : Ultrafilter ℕ) : Prop :=
  Free U ∧ ∀ A : ℕ → Set ℕ, (∀ i, A i ∈ U) →
    ∃ X ∈ U, ∀ i, ∃ k, ∀ n : ℕ, k ≤ n → n ∈ X → n ∈ A i

def Slow (U : Ultrafilter ℕ) (h : ℕ → ℕ) : Prop :=
  Free (U.map h) ∧ ∀ H : ℕ → ℕ, {n | H (h n) < n} ∈ U

/-- Each output bit is determined by some finite initial segment of the input. -/
def Reads (F : Set ℕ → Set ℕ) : Prop :=
  ∀ n, ∃ k, ∀ x y : Set ℕ, (∀ i : ℕ, i < k → (i ∈ x ↔ i ∈ y)) → (n ∈ F x ↔ n ∈ F y)

def Strict (F : Set ℕ → Set ℕ) : Prop :=
  ∀ n, ∀ x y : Set ℕ, (∀ i : ℕ, i < n → (i ∈ x ↔ i ∈ y)) → (n ∈ F x ↔ n ∈ F y)

/-- Uniform finite quantifier depth over non-nested membership queries. -/
inductive Red (U : Ultrafilter ℕ) : ℕ → (Set ℕ → Prop) → Prop where
  | query (F : Set ℕ → Set ℕ) (h : Reads F) : Red U 0 (fun x => F x ∈ U)
  | sup {r : ℕ} (D : ℕ → Set ℕ → Prop) (h : ∀ i, Red U r (D i)) :
      Red U (r+1) (fun x => ∃ i, D i x)
  | inf {r : ℕ} (D : ℕ → Set ℕ → Prop) (h : ∀ i, Red U r (D i)) :
      Red U (r+1) (fun x => ∀ i, D i x)

theorem Free.tail {U : Ultrafilter ℕ} (hf : Free U) (k : ℕ) : {n : ℕ | k ≤ n} ∈ U := by
  induction k with
  | zero => exact Filter.univ_mem' (fun _ => Nat.zero_le _)
  | succ k ih =>
    have hk : ({k} : Set ℕ)ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr (hf k)
    exact mem_of_superset (inter_mem ih hk) fun n hn =>
      Nat.lt_of_le_of_ne hn.1 (Ne.symm hn.2)

end Idempotent_Ultrafilters
