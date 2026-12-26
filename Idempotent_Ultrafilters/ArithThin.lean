module

public import Idempotent_Ultrafilters.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Choosing a coherent infinite pattern on countably many rows

At each position prefer the bit one if infinitely many points of the
reservoir with the same preceding bits realize it. This condition can
be checked on a single candidate point, without coding a sequence of
reservoirs. Taking the least candidate sufficiently far out for each
prefix gives a diagonal set.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Arith.Rows

open Set
open scoped Classical

variable (D : Set ℕ) (P : ℕ × ℕ → Prop)

def Agree (k x y : ℕ) : Prop := ∀ i < k, P (i,x) ↔ P (i,y)

def Positive (k x : ℕ) : Set ℕ := {y ∈ D | Agree P k x y ∧ P (k,y)}

def Prefix (k : ℕ) : Set ℕ :=
  {x ∈ D | ∀ i < k, P (i,x) ↔ (Positive D P i x).Infinite}

def Bit (k : ℕ) := {y ∈ Prefix D P k | P (k,y)}.Infinite

def First (k x : ℕ) :=
  k ≤ x ∧ x ∈ Prefix D P k ∧ ∀ y, k ≤ y → y ∈ Prefix D P k → x ≤ y

def Diagonal : Set ℕ := {x | ∃ k, First D P k x}

variable {D P} {k j x y : ℕ}

theorem younger (hx : x ∈ Prefix D P k) (h : j ≤ k) : x ∈ Prefix D P j :=
  ⟨hx.1,fun i hi => hx.2 i (hi.trans_le h)⟩

theorem same (D : Set ℕ) (h : Agree P k x y) :
    Positive D P k x = Positive D P k y := by
  have eq (z : ℕ) : Agree P k x z ↔ Agree P k y z :=
    ⟨fun h' i hi => (h i hi).symm.trans (h' i hi),
      fun h' i hi => (h i hi).trans (h' i hi)⟩
  ext z
  exact and_congr Iff.rfl (and_congr (eq z) Iff.rfl)

theorem coherent (hx : x ∈ Prefix D P k) (hy : y ∈ Prefix D P k) : Agree P k x y := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have a : Agree P i x y := fun j hj => ih j hj (hj.trans hi)
    rw [hx.2 i hi,hy.2 i hi,same D a]

theorem admit (hx : x ∈ Prefix D P k) (hy : y ∈ D) (ha : Agree P k x y) :
    y ∈ Prefix D P k := by
  refine ⟨hy,fun i hi => ?_⟩
  have h : Agree P i x y := fun j hj => ha j (hj.trans hi)
  rw [← ha i hi,hx.2 i hi,same D h]

theorem bit_iff (hx : x ∈ Prefix D P k) :
    Bit D P k ↔ (Positive D P k x).Infinite := by
  have eq : {y ∈ Prefix D P k | P (k,y)} = Positive D P k x := by
    ext y
    exact ⟨fun h => ⟨h.1.1,coherent hx h.1,h.2⟩,
      fun h => ⟨admit hx h.1 h.2.1,h.2.2⟩⟩
  rw [Bit,eq]

theorem step (hx : x ∈ Prefix D P k) :
    x ∈ Prefix D P (k+1) ↔ (P (k,x) ↔ Bit D P k) := by
  rw [bit_iff hx]
  refine ⟨fun h => h.2 k (Nat.lt_succ_self _),fun h => ⟨hx.1,?_⟩⟩
  intro i hi
  rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with e|rfl
  · exact hx.2 i e
  · exact h

theorem infinite (P : ℕ × ℕ → Prop) (hi : D.Infinite) (k : ℕ) :
    (Prefix D P k).Infinite := by
  induction k with
  | zero => exact hi.mono fun _ hx => ⟨hx,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    by_cases e : Bit D P k
    · apply Set.Infinite.mono (s := {y ∈ Prefix D P k | P (k,y)}) _ e
      exact fun _ hx => (step hx.1).mpr (iff_of_true hx.2 e)
    · have hf : {y ∈ Prefix D P k | P (k,y)}.Finite := not_not.mp e
      apply (ih.sdiff hf).mono
      exact fun _ hx => (step hx.1).mpr (iff_of_false (fun p => hx.2 ⟨hx.1,p⟩) e)

theorem first_exists (P : ℕ × ℕ → Prop) (hi : D.Infinite) (k : ℕ) :
    ∃ x, First D P k x := by
  have ex : ∃ x, k ≤ x ∧ x ∈ Prefix D P k := by
    obtain ⟨x,hx,hk⟩ := (infinite P hi k).exists_gt k
    exact ⟨x,hk.le,hx⟩
  exact ⟨Nat.find ex,(Nat.find_spec ex).1,(Nat.find_spec ex).2,
    fun _ hk hm => Nat.find_min' ex ⟨hk,hm⟩⟩

theorem First.unique (hx : First D P k x) (hy : First D P k y) : x = y :=
  le_antisymm (hx.2.2 _ hy.1 hy.2.1) (hy.2.2 _ hx.1 hx.2.1)

theorem diagonal_inf (P : ℕ × ℕ → Prop) (hi : D.Infinite) : (Diagonal D P).Infinite := by
  apply infinite_of_forall_exists_gt
  intro i
  obtain ⟨x,hx⟩ := first_exists P hi (i+1)
  exact ⟨x,⟨i+1,hx⟩,hx.1⟩

theorem diagonal_sub (D : Set ℕ) (P : ℕ × ℕ → Prop) : Diagonal D P ⊆ D := by
  rintro _ ⟨_,hx⟩
  exact hx.2.1.1

theorem diagonal_tail (P : ℕ × ℕ → Prop) (hi : D.Infinite) (i : ℕ) :
    ∃ k, ∀ x ∈ Diagonal D P, k ≤ x → (P (i,x) ↔ Bit D P i) := by
  choose f hf using first_exists P hi
  obtain ⟨b,hb⟩ := ((finite_Iic i).image f).bddAbove
  refine ⟨b+1,?_⟩
  rintro x ⟨j,hx⟩ hk
  have lt : i < j := by
    by_contra! hj
    exact Nat.not_succ_le_self b (hk.trans (hb ⟨j,hj,(hf j).unique hx⟩))
  exact (step (younger hx.2.1 lt.le)).mp (younger hx.2.1 lt)

theorem diagonal_rows (P : ℕ × ℕ → Prop) (hi : D.Infinite)
    {U : Ultrafilter ℕ} (hu : Free U) (hd : Diagonal D P ∈ U) (i : ℕ) :
    {x | P (i,x)} ∈ U ↔ Bit D P i := by
  obtain ⟨k,hk⟩ := diagonal_tail P hi i
  have ht := Filter.inter_mem hd (hu.tail k)
  constructor
  · intro h
    obtain ⟨x,⟨hx,hk'⟩,hp⟩ := Filter.nonempty_of_mem (Filter.inter_mem ht h)
    exact (hk x hx hk').mp hp
  · exact fun b => Filter.mem_of_superset ht fun x hx => (hk x hx.1 hx.2).mpr b

end Idempotent_Ultrafilters.Higher.Arith.Rows
