module

public import Idempotent_Ultrafilters.BlockSums

/-! # Ordered finite condensations and eventual finite-sums refinement -/

@[expose] public section

namespace Idempotent_Ultrafilters.Blocks

variable {x y z : ℕ → ℕ}

def Condensation (y x : ℕ → ℕ) : Prop :=
  ∃ s : ℕ → Finset ℕ, (∀ i, (s i).Nonempty) ∧
    (∀ i j, i < j → ∀ a ∈ s i, ∀ b ∈ s j, a < b) ∧
    ∀ i, y i = ∑ a ∈ s i, x a

def EventuallyCondenses (y x : ℕ → ℕ) : Prop :=
  ∃ m, Condensation (Stream'.drop m y) x

theorem Condensation.block (h : Condensation y x) (hx : Block x) : Block y := by
  obtain ⟨s,ne,ord,e⟩ := h
  refine ⟨fun i => ?_,fun i j hij => ?_⟩
  · rw [e]
    exact hx.sum_ne_zero (ne i)
  · rw [e,e]
    exact (hx.ordered_sums (ne _) (ne _)).mpr (ord _ _ hij)

theorem Condensation.index_le {s : ℕ → Finset ℕ} (ne : ∀ i, (s i).Nonempty)
    (ord : ∀ i j, i < j → ∀ a ∈ s i, ∀ b ∈ s j, a < b) :
    ∀ i, ∀ a ∈ s i, i ≤ a := by
  intro i
  induction i with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ i ih =>
    obtain ⟨a,ha⟩ := ne i
    exact fun b hb => (ih a ha).trans_lt (ord _ _ (Nat.lt_succ_self i) a ha b hb)

theorem Condensation.fs_subset (h : Condensation y x) (k : ℕ) : FS y k ⊆ FS x k := by
  obtain ⟨s,ne,ord,e⟩ := h
  intro n hn
  obtain ⟨t,ht,kt,rfl⟩ := mem_FS_iff.mp hn
  apply mem_FS_iff.mpr
  refine ⟨t.biUnion s,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := ht
    obtain ⟨a,ha⟩ := ne i
    exact ⟨a,Finset.mem_biUnion.mpr ⟨i,hi,ha⟩⟩
  · intro a ha
    obtain ⟨i,hi,hai⟩ := Finset.mem_biUnion.mp ha
    exact (kt i hi).trans (index_le ne ord i a hai)
  · rw [Finset.sum_biUnion]
    · exact Finset.sum_congr rfl (fun i _ => e i)
    · intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro a ha hb
      rcases lt_or_gt_of_ne hij with lt | gt
      · exact lt_irrefl _ (ord _ _ lt a ha a hb)
      · exact lt_irrefl _ (ord _ _ gt a hb a ha)

theorem Block.drop (h : Block y) (m : ℕ) : Block (Stream'.drop m y) :=
  ⟨fun i => h.1 (i+m),fun i j lt => h.2 (i+m) (j+m) (Nat.add_lt_add_right lt m)⟩

theorem FS_drop (x : ℕ → ℕ) (m k : ℕ) : FS (Stream'.drop m x) k = FS x (m+k) := by
  exact congrArg (fun a : Stream' ℕ => {n | Hindman.FS a n}) (Stream'.drop_drop k m x)

theorem condensation_iff (hx : Block x) (hy : Block y) :
    Condensation y x ↔ ∀ i, y i ∈ FS x 0 := by
  constructor
  · intro h i
    exact h.fs_subset 0 (Hindman.FS.singleton y i)
  · intro h
    choose s ne _ e using fun i => mem_FS_iff.mp (h i)
    refine ⟨s,ne,?_,e⟩
    intro i j hij
    apply (hx.ordered_sums (ne i) (ne j)).mp
    rw [← e,← e]
    exact hy.2 _ _ hij

theorem EventuallyCondenses.refines (h : EventuallyCondenses y x) : Refines y x := by
  obtain ⟨m,hm⟩ := h
  intro k
  exact ⟨m+k, (FS_drop y m k) ▸ hm.fs_subset k⟩

theorem refines_iff (hx : Block x) (hy : Block y) :
    Refines y x ↔ EventuallyCondenses y x := by
  refine ⟨fun h => ?_, EventuallyCondenses.refines⟩
  obtain ⟨m,hm⟩ := h 0
  exact ⟨m,(condensation_iff hx (hy.drop m)).mpr fun i =>
    hm (Hindman.FS.singleton (Stream'.drop m y) i)⟩

theorem Refines.trans (h : Refines z y) (g : Refines y x) : Refines z x := by
  intro k
  obtain ⟨i,hi⟩ := g k
  obtain ⟨j,hj⟩ := h i
  exact ⟨j,hj.trans hi⟩

theorem EventuallyCondenses.trans (h : EventuallyCondenses z y) (g : EventuallyCondenses y x)
    (hx : Block x) (hz : Block z) : EventuallyCondenses z x :=
  (refines_iff hx hz).mp (h.refines.trans g.refines)

end Idempotent_Ultrafilters.Blocks
