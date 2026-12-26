module

public import Idempotent_Ultrafilters.Words
public import Idempotent_Ultrafilters.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # From ordered unions of words to additive idempotents -/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

open Filter

/-- Read a nonempty finite word as a binary support. -/
def encode (s : Word) : ℕ := ∑ i ∈ s.val, 2 ^ i

theorem lo_lt_encode (s : Word) : lo s < encode s := by
  apply (show lo s < 2 ^ lo s from Nat.lt_two_pow_self).trans_le
  unfold encode
  rw [← Finset.add_sum_erase _ _ (show lo s ∈ s.val from s.val.min'_mem s.property)]
  exact Nat.le_add_right _ _

theorem encode_glue {s t : Word} (h : hi s < lo t) :
    encode (glue s t) = encode s + encode t := by
  have hd : Disjoint s.val t.val := by
    refine Finset.disjoint_left.mpr fun i his hit => ?_
    exact h.not_ge ((Finset.min'_le _ _ hit).trans (Finset.le_max' _ _ his))
  exact Finset.sum_union hd

/-- Freeness of the minimum marginal ensures that almost every inner word
starts above any fixed outer word. There the ordered section is exactly
the pullback of an additive translate. -/
theorem image_idempotent {q : Ultrafilter Word} (hl : Free (q.map lo))
    (hs : ∀ A : Mask, A ∈ q ↔ {s | sec A s ∈ q} ∈ q) :
    Free (q.map encode) ∧ Idempotent (q.map encode) := by
  constructor
  · intro n hn
    have h : ∀ᶠ s in q, n ≤ lo s := hl.tail n
    have e : ∀ᶠ s in q, encode s = n := hn
    obtain ⟨s, hle, he⟩ := (h.and e).exists
    exact (hle.trans_lt (lo_lt_encode s)).ne he.symm
  · intro A
    rw [Ultrafilter.mem_map, hs]
    change (∀ᶠ s in q, ∀ᶠ t in q, hi s < lo t ∧ encode (glue s t) ∈ A) ↔
      ∀ᶠ s in q, ∀ᶠ t in q, encode t + encode s ∈ A
    refine eventually_congr (Eventually.of_forall fun s => ?_)
    have h : ∀ᶠ t in q, hi s < lo t := hl.tail (hi s + 1)
    refine eventually_congr (h.mono fun t ht => ?_)
    rw [and_iff_right ht, encode_glue ht, Nat.add_comm]

end Idempotent_Ultrafilters.Words
