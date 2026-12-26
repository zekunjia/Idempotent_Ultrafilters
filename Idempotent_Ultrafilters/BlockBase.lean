module

public import Idempotent_Ultrafilters.Binary
public import Mathlib.Combinatorics.Hindman

/-! # Tails of finite-sums sets -/

@[expose] public section

namespace Idempotent_Ultrafilters.Blocks

def Block (x : ℕ → ℕ) : Prop :=
  (∀ i, x i ≠ 0) ∧ ∀ i j, i < j → Binary.high (x i) < Binary.low (x j)

def FS (x : ℕ → ℕ) (k : ℕ) : Set ℕ := {n | Hindman.FS (Stream'.drop k x) n}

def Refines (y x : ℕ → ℕ) : Prop := ∀ k, ∃ m, FS y m ⊆ FS x k

theorem tail_mono (x : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) : FS x m ⊆ FS x n := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
  intro m hm
  apply Hindman.FS_iter_tail_sub_FS (Stream'.drop n x) p
  exact (congrArg (fun a : Stream' ℕ => Hindman.FS a m) (Stream'.drop_drop p n x)).symm ▸ (show Hindman.FS (Stream'.drop (n+p) x) m from hm)

private theorem fs_pos {x : Stream' ℕ} {m : ℕ} (h : Hindman.FS x m)
    (hp : ∀ i, x i ≠ 0) : m ≠ 0 := by
  induction h with
  | head a => exact hp 0
  | of_tail a _ _ ih => exact ih (fun i => hp (i+1))
  | cons a _ _ _ => exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero (hp 0)) _)

theorem Block.nonzero {x : ℕ → ℕ} (hx : Block x) (n : ℕ) : 0 ∉ FS x n :=
  fun h => fs_pos h (fun i => hx.1 (i+n)) rfl

end Idempotent_Ultrafilters.Blocks
