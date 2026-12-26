module

public import Idempotent_Ultrafilters.WordImage
public import Idempotent_Ultrafilters.Binary
public import Mathlib.Combinatorics.Colex

/-!
# Binary supports and compression of endpoints

Positive natural numbers are read as finite nonempty supports. An additive
idempotent gives a measure invariant under taking ordered sections. Applying
a monotone map to every support position preserves this property when the
new minimum marginal is free, even if the map collapses adjacent positions.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

open Filter

def decode (n : ℕ) : Word :=
  if h : n.bitIndices.toFinset.Nonempty then ⟨_, h⟩ else ⟨{0}, by simp⟩

theorem decode_val {n : ℕ} (h : n ≠ 0) : (decode n).val = n.bitIndices.toFinset := by
  have he : n.bitIndices.toFinset.Nonempty := by
    by_contra hn
    have hs := Finset.sum_toFinset_bitIndices_two_pow n
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hs
    exact h hs.symm
  unfold decode
  rw [dite_eq_left he]

theorem encode_decode {n : ℕ} (h : n ≠ 0) : encode (decode n) = n := by
  rw [encode, decode_val h, Finset.sum_toFinset_bitIndices_two_pow]

theorem decode_encode (s : Word) : decode (encode s) = s := by
  have h : encode s ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (lo_lt_encode s))
  exact Subtype.ext ((decode_val h).trans (Finset.toFinset_bitIndices_sum_two_pow s.val))

def Ordered (q : Ultrafilter Word) : Prop :=
  Free (q.map lo) ∧ ∀ A : Mask, A ∈ q ↔ {s | sec A s ∈ q} ∈ q

theorem Ordered.high_free {q : Ultrafilter Word} (h : Ordered q) : Free (q.map hi) := by
  intro i he
  have hl : ∀ᶠ s in q, i < lo s := h.1.tail (i+1)
  have hh : ∀ᶠ s in q, hi s = i := he
  obtain ⟨s, hs, ht⟩ := (hl.and hh).exists
  exact (hs.trans_le (lo_le_hi s)).ne ht.symm

theorem ordered_decode {u : Ultrafilter ℕ} (hf : Free u) (hi' : Idempotent u) :
    Ordered (u.map decode) := by
  have hpos : ∀ᶠ n in u, n ≠ 0 := Ultrafilter.compl_mem_iff_notMem.mpr (hf 0)
  have hl (i : ℕ) : ∀ᶠ n in u, i < lo (decode n) := by
    have hm : ∀ᶠ n in u, 2 ^ (i+1) ∣ n := hi'.multiples (Nat.pow_pos (by decide))
    refine (hpos.and hm).mono ?_
    rintro _ ⟨hn, k, rfl⟩
    have he : lo (decode (2^(i+1)*k)) ∈ (decode (2^(i+1)*k)).val :=
      Finset.min'_mem _ _
    rw [decode_val hn, List.mem_toFinset, Nat.bitIndices_two_pow_mul, List.mem_map] at he
    obtain ⟨j, _, hj⟩ := he
    rw [← hj]
    exact Nat.lt_add_left _ (Nat.lt_succ_self i)
  constructor
  · intro i he
    have hh : ∀ᶠ n in u, lo (decode n) = i := he
    obtain ⟨_, hs, ht⟩ := ((hl i).and hh).exists
    exact hs.ne ht.symm
  intro A
  rw [Ultrafilter.mem_map, hi']
  change (∀ᶠ n in u, ∀ᶠ m in u, decode (m+n) ∈ A) ↔
    ∀ᶠ n in u, ∀ᶠ m in u,
      hi (decode n) < lo (decode m) ∧ glue (decode n) (decode m) ∈ A
  apply eventually_congr
  refine hpos.mono fun n hn => eventually_congr ?_
  refine (hpos.and (hl (hi (decode n)))).mono fun m ⟨hm, hmn⟩ => ?_
  have he : decode (m+n) = glue (decode n) (decode m) := by
    rw [← decode_encode (glue _ _), encode_glue hmn, encode_decode hn, encode_decode hm,
      Nat.add_comm]
  rw [he, and_iff_right hmn]

def compress (k : ℕ → ℕ) (s : Word) : Word := ⟨s.val.image k, s.property.image k⟩

theorem lo_compress {k : ℕ → ℕ} (hk : Monotone k) (s : Word) :
    lo (compress k s) = k (lo s) := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_image_of_mem k (s.val.min'_mem s.property))
  · apply Finset.le_min'
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact hk (Finset.min'_le _ _ hi)

theorem hi_compress {k : ℕ → ℕ} (hk : Monotone k) (s : Word) :
    hi (compress k s) = k (hi s) := by
  apply le_antisymm
  · apply Finset.max'_le
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact hk (Finset.le_max' _ _ hi)
  · exact Finset.le_max' _ _ (Finset.mem_image_of_mem k (s.val.max'_mem s.property))

theorem compress_glue (k : ℕ → ℕ) (s t : Word) :
    compress k (glue s t) = glue (compress k s) (compress k t) :=
  Subtype.ext (Finset.image_union _ _)

theorem Ordered.compress_map {q : Ultrafilter Word} (h : Ordered q)
    (k : ℕ → ℕ) (hl : Free ((q.map (compress k)).map lo)) :
    Ordered (q.map (compress k)) := by
  refine ⟨hl, ?_⟩
  intro A
  rw [Ultrafilter.mem_map, h.2]
  change (∀ᶠ s in q, ∀ᶠ t in q, hi s < lo t ∧ compress k (glue s t) ∈ A) ↔
    ∀ᶠ s in q, ∀ᶠ t in q, hi (compress k s) < lo (compress k t) ∧
      glue (compress k s) (compress k t) ∈ A
  refine eventually_congr (Eventually.of_forall fun s => eventually_congr ?_)
  have h₁ : ∀ᶠ t in q, hi s < lo t := h.1.tail (hi s + 1)
  have h₂ : ∀ᶠ t in q, hi (compress k s) < lo (compress k t) :=
    hl.tail (hi (compress k s) + 1)
  refine (h₁.and h₂).mono fun t ht => ?_
  rw [and_iff_right ht.1, and_iff_right ht.2, compress_glue]

end Idempotent_Ultrafilters.Words
