module

public import Idempotent_Ultrafilters.BlockCompact
public import Idempotent_Ultrafilters.NumericEndpoints

/-!
# Prescribed binary marginals of additive idempotents

The two prescribed filters give a directed family of endpoint constraints.
To preserve any one constraint under addition, put the next summand strictly
above the highest occupied bit of the first. This allows the two marginals
to be chosen independently.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Binary

open Filter Words

private theorem realizes_pair {i j : ℕ} (h : i < j) :
    ∃ n : ℕ, n ≠ 0 ∧ low n = i ∧ high n = j := by
  let s : Word := ⟨{i, j}, by simp⟩
  refine ⟨encode s, Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt (lo_lt_encode s)), ?_, ?_⟩
  · rw [low_encode]
    simp [s, lo, min_eq_left h.le]
  · rw [high_encode]
    simp [s, hi, max_eq_right h.le]

/-- Every ordered pair of free ultrafilters occurs as the least and greatest
binary positions of a single free additive idempotent. -/
theorem prescribed_endpoints {V W : Ultrafilter ℕ} (hv : Free V) (hw : Free W) :
    ∃ q : Ultrafilter ℕ, Free q ∧ Idempotent q ∧ q.map low = V ∧ q.map high = W := by
  let C := {A : Set ℕ // A ∈ V} × {B : Set ℕ // B ∈ W}
  let _ : Nonempty C := ⟨⟨⟨Set.univ, univ_mem⟩, ⟨Set.univ, univ_mem⟩⟩⟩
  let t (c : C) := {n : ℕ | n ≠ 0 ∧ low n ∈ c.1.val ∧ high n ∈ c.2.val}
  have dir : Directed (· ⊇ ·) t := by
    intro a b
    refine ⟨⟨⟨_, inter_mem a.1.property b.1.property⟩, ⟨_, inter_mem a.2.property b.2.property⟩⟩,
      fun _ h => ⟨h.1, h.2.1.1, h.2.2.1⟩, fun _ h => ⟨h.1, h.2.1.2, h.2.2.2⟩⟩
  have ne (c : C) : (t c).Nonempty := by
    obtain ⟨i, hi⟩ := Ultrafilter.nonempty_of_mem c.1.property
    obtain ⟨j, hj, lt⟩ := Ultrafilter.nonempty_of_mem (inter_mem c.2.property (hw.tail (i+1)))
    obtain ⟨n, hn, hl, hh⟩ := realizes_pair (show i < j from lt)
    exact ⟨n, hn, hl.symm ▸ hi, hh.symm ▸ hj⟩
  have add (c : C) (a : ℕ) (ha : a ∈ t c) : ∃ d : C, ∀ b ∈ t d, a + b ∈ t c := by
    refine ⟨⟨⟨_, hv.tail (high a + 1)⟩, c.2⟩, fun b hb => ?_⟩
    obtain ⟨hl, hh⟩ := split_add ha.1 hb.1 ((pow_dvd_iff hb.1).mpr hb.2.1)
    rw [Nat.add_comm]
    exact ⟨Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero hb.1) _),
      hl.symm ▸ ha.2.1, hh.symm ▸ hb.2.2⟩
  obtain ⟨q, idem, h⟩ := Blocks.common_idempotent t dir ne add
  have l : q.map low = V := by
    apply Ultrafilter.coe_le_coe.mp
    intro A hA
    change low ⁻¹' A ∈ q
    exact mem_of_superset (h ⟨⟨A,hA⟩,⟨_,univ_mem⟩⟩) fun _ hx => hx.2.1
  have r : q.map high = W := by
    apply Ultrafilter.coe_le_coe.mp
    intro B hB
    change high ⁻¹' B ∈ q
    exact mem_of_superset (h ⟨⟨_,univ_mem⟩,⟨B,hB⟩⟩) fun _ hx => hx.2.2
  refine ⟨q, ?_, idem, l, r⟩
  intro n hn
  apply hv (low n)
  rw [← l]
  rw [Ultrafilter.mem_map]
  exact mem_of_superset hn fun m he => congrArg low (show m = n from he)

end Idempotent_Ultrafilters.Binary
