module

public import Idempotent_Ultrafilters.SampleMenuTable
public import Idempotent_Ultrafilters.SampleMenuBundle
public import Idempotent_Ultrafilters.UniverseSearchRule

/-! # Finite constraints for paired choices -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.MenuTable

open ForcingName Set

variable {M N : Set V}

open Track Menu
open scoped symmDiff

noncomputable def key (s : ℕ → V) (u : ℕ → ℕ) (a i : ℕ) :=
  ZFSet.pair (s i) (nat (slot u a i))

def Check (T : MenuTable) (A : V) : Query :=
  fun n X s u => ∀ i < n,
    (∀ j < n, ZFSet.pair (key s u 0 i) (key s u 0 j) ∈ T.compat ∧
      ZFSet.pair (key s u 1 i) (key s u 1 j) ∈ T.compat) ∧
    (s i ∈ A ↔ ¬ (key s u 0 i ∈ T.mask ↔ key s u 1 i ∈ T.mask)) ∧
    i ≤ slot u 2 i ∧ (slot u 2 i < n → slot u 2 i ∈ X) ∧
    ∀ j < i, Bases.cell j (slot u 2 i) < n →
      key s u 0 (Bases.cell j (slot u 2 i)) ∈ T.row ∧
      key s u 1 (Bases.cell j (slot u 2 i)) ∈ T.row

variable {T : MenuTable} {A : V} {s : ℕ → V} {X : Set ℕ} {u : ℕ → ℕ}

theorem check_down {n m : ℕ} (e : n ≤ m) (p : T.Check A m X s u) : T.Check A n X s u := by
  intro i hi
  obtain ⟨co,bit,le,mem,row⟩ := p i (lt_of_lt_of_le hi e)
  exact ⟨fun j hj => co j (lt_of_lt_of_le hj e),bit,le,
    fun ht => mem (lt_of_lt_of_le ht e),fun j hj ht => row j hj (lt_of_lt_of_le ht e)⟩

end Idempotent_Ultrafilters.Universe.Sample.MenuTable
