module

public import Idempotent_Ultrafilters.UniformBarrierRank

/-!
# Countable-rank uniform families and barriers

Sections strip off the minimum element. Restricting a uniform family to
any infinite subset of its base preserves the full ordinal rank. Its
members meet every infinite branch in an initial segment. For a barrier
we also require the stronger antichain condition under inclusion.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Set
open scoped Ordinal

namespace Barrier

abbrev Family := Set (Finset ℕ)

/-- Restriction to finite subsets of Y. -/
def restrictTo (B : Family) (Y : Set ℕ) : Family := {s ∈ B | (s : Set ℕ) ⊆ Y}

/-- The section at n, with the minimum n removed. -/
def after (B : Family) (n : ℕ) : Family :=
  {s | (s : Set ℕ) ⊆ Ioi n ∧ insert n s ∈ B}

def Starts (s : Finset ℕ) (Y : Set ℕ) : Prop :=
  (s : Set ℕ) ⊆ Y ∧ ∀ i ∈ s, ∀ j ∈ Y, j ∉ s → i < j

/-- Recursion on the sections at each possible first element. -/
inductive Uniform : Ordinal.{0} → Set ℕ → Family → Prop where
  | zero (X : Set ℕ) : Uniform 0 X {∅}
  | node {α : Ordinal.{0}} {X : Set ℕ} {B : Family} {a : ℕ → Ordinal.{0}}
      (ne : ∅ ∉ B) (sub : ∀ s ∈ B, (s : Set ℕ) ⊆ X)
      (r : Ranks α X a)
      (child : ∀ n ∈ X, Uniform (a n) (X ∩ Ioi n) (after B n)) : Uniform α X B

variable {α : Ordinal.{0}} {X Y : Set ℕ} {B : Family}

theorem Uniform.small (u : Uniform α X B) : α < ω₁ := by
  cases u with
  | zero => exact Ordinal.omega_pos 1
  | node _ _ r _ => exact r.1

theorem Uniform.inside (u : Uniform α X B) : ∀ s ∈ B, (s : Set ℕ) ⊆ X := by
  cases u with
  | zero => simp
  | node _ sub _ _ => exact sub

theorem infinite_tail (hy : Y.Infinite) (n : ℕ) : (Y ∩ Ioi n).Infinite :=
  (hy.sdiff (finite_Iic n)).mono (show Y \ Iic n ⊆ Y ∩ Ioi n from
    fun i ha => ⟨ha.1,lt_of_not_ge (show ¬ i ≤ n from ha.2)⟩)

private theorem after_restrictTo {n : ℕ} (hn : n ∈ Y) (B : Family) :
    after (restrictTo B Y) n = restrictTo (after B n) (Y ∩ Ioi n) := by
  ext s
  change (_ ∧ (_ ∧ (↑(insert n s) : Set ℕ) ⊆ Y)) ↔ (_ ∧ _)
  rw [Finset.coe_insert,insert_subset_iff]
  exact ⟨fun ⟨h,hs,_,hy⟩ => ⟨⟨h,hs⟩,subset_inter hy h⟩,
    fun ⟨⟨h,hs⟩,hy⟩ => ⟨h,hs,hn,hy.trans inter_subset_left⟩⟩

theorem Uniform.shrink (u : Uniform α X B) (sub : Y ⊆ X) (hy : Y.Infinite) :
    Uniform α Y (restrictTo B Y) := by
  induction u generalizing Y with
  | zero =>
    have e : restrictTo {∅} Y = {∅} := by ext s; simp [restrictTo]; aesop
    rw [e]
    exact .zero _
  | @node α X B a ne _ r _ ih =>
    refine .node (fun e => ne e.1) (fun _ h => h.2) (r.shrink sub hy) (fun n hn => ?_)
    rw [after_restrictTo hn]
    exact ih _ (sub hn) (inter_subset_inter_left _ sub) (infinite_tail hy n)

/-- The initial-segment condition holds for every infinite subset,
not merely for members of a specific ultrafilter. -/
theorem Uniform.initial (u : Uniform α X B) (sub : Y ⊆ X) (hy : Y.Infinite) :
    ∃ s ∈ B, Starts s Y := by
  induction u generalizing Y with
  | zero => exact ⟨∅,rfl,by simp [Starts]⟩
  | @node α X B a ne _ r _ ih =>
    let n := Function.argminOn id Y hy.nonempty
    have hn : n ∈ Y := Function.argminOn_mem _ _ _
    obtain ⟨s,⟨_,hs⟩,inc,st⟩ :=
      ih n (sub hn) (inter_subset_inter_left _ sub) (infinite_tail hy n)
    refine ⟨insert n s,hs,?_,?_⟩
    · rw [Finset.coe_insert]
      exact insert_subset hn (inc.trans inter_subset_left)
    intro i hi j hj out
    have ng : n < j := lt_of_le_of_ne (Function.argminOn_le id Y hj)
      (fun e => out (Finset.mem_insert.mpr (Or.inl e.symm)))
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ng
    · exact st _ hi _ ⟨hj,ng⟩ (fun e => out (Finset.mem_insert_of_mem e))

end Barrier

/-- A positive-rank uniform barrier on X, including the full front
condition and the stronger Sperner condition. -/
structure UniformBarrier (α : Ordinal.{0}) (X : Set ℕ) (B : Barrier.Family) : Prop where
  infinite : X.Infinite
  positive : 0 < α
  countable : α < ω₁
  uniform : Barrier.Uniform α X B
  inside : ∀ s ∈ B, (s : Set ℕ) ⊆ X
  hit : ∀ Y ⊆ X, Y.Infinite → ∃ s ∈ B, Barrier.Starts s Y
  antichain : ∀ s ∈ B, ∀ t ∈ B, s ⊆ t → s = t

end Idempotent_Ultrafilters.Selective
