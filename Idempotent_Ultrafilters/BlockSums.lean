module

public import Idempotent_Ultrafilters.BlockBase
public import Idempotent_Ultrafilters.NumericEndpoints
public import Idempotent_Ultrafilters.WordEndpoints

/-! # Finite-sums witnesses and their ordered binary supports -/

@[expose] public section

namespace Idempotent_Ultrafilters.Blocks

open Binary Words

variable {x : ℕ → ℕ} {t s : Finset ℕ}

private theorem witness {a : Stream' ℕ} {m : ℕ} (h : Hindman.FS a m)
    (x : ℕ → ℕ) (k : ℕ) (e : a = Stream'.drop k x) :
    ∃ s : Finset ℕ, s.Nonempty ∧ (∀ i ∈ s, k ≤ i) ∧ m = ∑ i ∈ s, x i := by
  induction h generalizing k with
  | head a =>
    subst a
    exact ⟨{k}, by simp, by simp, by simp [Stream'.get, Stream'.drop]⟩
  | of_tail a m _ ih =>
    subst a
    obtain ⟨s,hs,hm,rfl⟩ := ih (k+1) Stream'.tail_drop'
    exact ⟨s,hs,fun i hi => Nat.le_of_succ_le (hm i hi),rfl⟩
  | cons a m _ ih =>
    subst a
    obtain ⟨s,hs,hm,rfl⟩ := ih (k+1) Stream'.tail_drop'
    have hk : k ∉ s := fun h => Nat.lt_irrefl k (hm k h)
    refine ⟨insert k s, Finset.insert_nonempty _ _, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | h
      · exact le_rfl
      · exact Nat.le_of_succ_le (hm _ h)
    · simp [hk, Stream'.get, Stream'.drop]

theorem mem_FS_iff {k m : ℕ} :
    m ∈ FS x k ↔ ∃ s : Finset ℕ, s.Nonempty ∧ (∀ i ∈ s, k ≤ i) ∧ m = ∑ i ∈ s, x i := by
  constructor
  · exact fun h => witness h x k rfl
  · rintro ⟨s,hs,lo,rfl⟩
    have e : (∑ i ∈ s.image (· - k), (Stream'.drop k x).get i) = ∑ i ∈ s, x i := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro i hi
        exact congrArg x (Nat.sub_add_cancel (lo i hi))
      · intro i hi j hj eq
        have le := lo i hi
        have le' := lo j hj
        dsimp at eq
        omega
    rw [← e]
    exact Hindman.FS.finsetSum _ _ (hs.image _)

private theorem edges {n : ℕ} (hn : n ≠ 0) :
    low n ∈ n.bitIndices.toFinset ∧ high n ∈ n.bitIndices.toFinset ∧
    ∀ i ∈ n.bitIndices.toFinset, low n ≤ i ∧ i ≤ high n := by
  have l := low_encode (decode n)
  have r := high_encode (decode n)
  rw [encode_decode hn] at l r
  rw [l,r,← decode_val hn]
  exact ⟨Finset.min'_mem _ _, Finset.max'_mem _ _,
    fun i hi => ⟨Finset.min'_le _ _ hi, Finset.le_max' _ _ hi⟩⟩

theorem Block.separated (hx : Block x) {i j : ℕ} (h : i < j)
    {u v : ℕ} (hu : u ∈ (x i).bitIndices.toFinset) (hv : v ∈ (x j).bitIndices.toFinset) :
    u < v :=
  ((edges (hx.1 i)).2.2 _ hu).2.trans_lt
    ((hx.2 _ _ h).trans_le ((edges (hx.1 j)).2.2 _ hv).1)

theorem Block.disjoint (hx : Block x) {i j : ℕ} (h : i ≠ j) :
    Disjoint (x i).bitIndices.toFinset (x j).bitIndices.toFinset := by
  apply Finset.disjoint_left.mpr
  intro z hu hv
  rcases lt_or_gt_of_ne h with lt | gt
  · exact lt_irrefl z (hx.separated lt hu hv)
  · exact lt_irrefl z (hx.separated gt hv hu)

/-- The binary expansions of distinct summands do not interact. -/
theorem Block.sum_support (hx : Block x) (s : Finset ℕ) :
    (∑ i ∈ s, x i).bitIndices.toFinset = s.biUnion fun i => (x i).bitIndices.toFinset := by
  let u := s.biUnion fun i => (x i).bitIndices.toFinset
  have e : (∑ i ∈ s, x i) = ∑ j ∈ u, 2 ^ j := by
    unfold u
    rw [Finset.sum_biUnion (fun _ _ _ _ h => hx.disjoint h)]
    simp only [Finset.sum_toFinset_bitIndices_two_pow]
  rw [e, Finset.toFinset_bitIndices_sum_two_pow]

theorem Block.sum_injective (hx : Block x) : Function.Injective (fun s : Finset ℕ => ∑ i ∈ s, x i) := by
  have sub (s t : Finset ℕ) (e : (∑ i ∈ s, x i) = ∑ i ∈ t, x i) : s ⊆ t := by
    intro i hi
    have u := (edges (hx.1 i)).1
    have hit : low (x i) ∈ (∑ j ∈ s, x j).bitIndices.toFinset := by
      rw [hx.sum_support]
      exact Finset.mem_biUnion.mpr ⟨i,hi,u⟩
    rw [e, hx.sum_support] at hit
    obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp hit
    by_cases h : i = j
    · exact h.symm ▸ hj
    exact (Finset.disjoint_left.mp (hx.disjoint h) u hij).elim
  exact fun s t h => Finset.Subset.antisymm (sub s t h) (sub t s h.symm)

theorem Block.sum_ne_zero (hx : Block x) (hs : s.Nonempty) : (∑ i ∈ s, x i) ≠ 0 := by
  intro e
  apply hx.nonzero 0
  exact mem_FS_iff.mpr ⟨s,hs,fun _ _ => Nat.zero_le _,e.symm⟩

theorem Block.ordered_sums (hx : Block x) (hs : s.Nonempty) (ht : t.Nonempty) :
    high (∑ i ∈ s, x i) < low (∑ i ∈ t, x i) ↔ ∀ i ∈ s, ∀ j ∈ t, i < j := by
  obtain ⟨_,hmax,bs⟩ := edges (hx.sum_ne_zero hs)
  obtain ⟨hmin,_,bt⟩ := edges (hx.sum_ne_zero ht)
  rw [hx.sum_support] at bs hmax bt hmin
  constructor
  · intro h i hi j hj
    have l := (edges (hx.1 i)).1
    have r := (edges (hx.1 j)).1
    have e : low (x i) < low (x j) := ((bs _ (Finset.mem_biUnion.mpr ⟨i,hi,l⟩)).2.trans_lt h).trans_le
      (bt _ (Finset.mem_biUnion.mpr ⟨j,hj,r⟩)).1
    rcases lt_trichotomy i j with a | rfl | a
    · exact a
    · exact (lt_irrefl _ e).elim
    · exact (lt_asymm e (hx.separated a r l)).elim
  · intro h
    obtain ⟨i,hi,u⟩ := Finset.mem_biUnion.mp hmax
    obtain ⟨j,hj,v⟩ := Finset.mem_biUnion.mp hmin
    exact hx.separated (h i hi j hj) u v

end Idempotent_Ultrafilters.Blocks
