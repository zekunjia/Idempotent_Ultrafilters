module

public import Idempotent_Ultrafilters.SeedOrderStep

/-!
# The union of the finite pairing orders

The least element of any nonempty set may be found in any stage meeting
the set: every element first appearing later is above all old elements.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.SeedOrder

open Set

variable {T x y : V} {i j : ℕ}

def stage (T : V) : ℕ → Rel
  | 0 => Initial T
  | n+1 => Next T (stage T n)

def Whole (T : V) (x y : V) := ∃ n, stage T n x y

theorem ordered (T : V) (n : ℕ) : Ordered T (stage T n) := by
  induction n with
  | zero => exact initial T
  | succ n ih => exact ih.next

theorem later (hij : i ≤ j) (he : stage T i x y) : stage T j x y := by
  induction j, hij using Nat.le_induction with
  | base => exact he
  | succ _ _ ih => exact Or.inl ih

theorem later_strict (hij : i ≤ j) (hx : stage T i x x) (hy : ¬ stage T i y y)
    (he : stage T j y y) : stage T j x y := by
  induction j, hij using Nat.le_induction with
  | base => exact (hy he).elim
  | succ j hle ih =>
    rcases next_diag.mp he with d|d
    · exact Or.inl (ih d)
    · exact Or.inr ⟨d,Or.inl (later hle hx)⟩

theorem whole (T : V) : Ordered T (Whole T) := by
  constructor
  · rintro x y ⟨n,hn⟩
    exact (ordered T n).inside hn
  · rintro x y ⟨n,hn⟩
    exact ⟨⟨n,((ordered T n).diag hn).1⟩,⟨n,((ordered T n).diag hn).2⟩⟩
  · rintro x y ⟨i,hi⟩ ⟨j,hj⟩
    exact (ordered T (max i j)).antisymm (later (le_max_left _ _) hi) (later (le_max_right _ _) hj)
  · rintro x y z ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨_,(ordered T (max i j)).trans (later (le_max_left _ _) hi) (later (le_max_right _ _) hj)⟩
  · rintro A ha ⟨z,hz⟩
    obtain ⟨i,hi⟩ := ha z hz
    let B := A ∩ {x | stage T i x x}
    obtain ⟨x,⟨hx,hx'⟩,hm⟩ := (ordered T i).least B (fun _ t => t.2) ⟨z,hz,hi⟩
    refine ⟨x,hx,fun y hy => ?_⟩
    by_cases he : stage T i y y
    · exact ⟨i,hm y ⟨hy,he⟩⟩
    obtain ⟨j,hj⟩ := ha y hy
    exact ⟨max i j,later_strict (le_max_left i j) hx' he (later (le_max_right _ _) hj)⟩

theorem contains (ht : ∀ b ∈ T, ∀ z ∈ b, z ∈ T) (hp : PureSeed x) (hx : x ∈ T) :
    Whole T x x := by
  induction hp with
  | ord ho => exact ⟨0,hx,hx,ho,ho,Or.inl rfl⟩
  | @pair a b _ _ ih jh =>
    have hab : ({a,b} : V) ∈ T := ht _ hx _ (ZFSet.mem_pair.mpr (Or.inr rfl))
    obtain ⟨i,hi⟩ := ih (ht _ hab _ (ZFSet.mem_pair.mpr (Or.inl rfl)))
    obtain ⟨j,hj⟩ := jh (ht _ hab _ (ZFSet.mem_pair.mpr (Or.inr rfl)))
    exact ⟨max i j + 1,pair_next (ordered T (max i j))
      (later (le_max_left _ _) hi) (later (le_max_right _ _) hj) hx⟩

end Idempotent_Ultrafilters.Universe.SeedOrder
