module

public import Idempotent_Ultrafilters.Recovery

/-! # Reading the two endpoint marginals on the natural numbers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

open Set Filter

theorem low_encode (s : Word) : Binary.low (encode s) = lo s := by
  have hn : encode s ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (lo_lt_encode s))
  apply le_antisymm
  · have hlow : lo s ∈ (encode s).bitIndices.toFinset := by
      rw [encode, Finset.toFinset_bitIndices_sum_two_pow]
      exact Finset.min'_mem _ _
    have hd : 2 ^ Binary.low (encode s) ∣ encode s := (Binary.pow_dvd_iff hn).mpr le_rfl
    obtain ⟨r, e⟩ := hd
    rw [e, List.mem_toFinset, Nat.bitIndices_two_pow_mul, List.mem_map] at hlow
    obtain ⟨i, _, he⟩ := hlow
    rw [← he]
    exact Nat.le_add_left _ _
  · apply (Binary.pow_dvd_iff hn).mp
    exact Finset.dvd_sum fun i hi => Nat.pow_dvd_pow 2 (Finset.min'_le _ _ hi)

theorem high_encode (s : Word) : Binary.high (encode s) = hi s := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · unfold encode
    rw [← Finset.add_sum_erase _ _ (show hi s ∈ s.val from s.val.max'_mem s.property)]
    exact Nat.le_add_right _ _
  · exact Nat.geomSum_lt (by decide) fun i hi' => Nat.lt_succ_of_le (Finset.le_max' _ _ hi')

variable {G : Indices} {p : WordFamily} {q : Evaluation} {X : Set ℕ}

theorem Aligned.numeric (ha : Aligned G p) (hd : LocallyDecided G p) :
    ∃ r : Evaluation, LocalIdempotent G r univ ∧
      ∀ u ∈ G, (r u).map Binary.low = u ∧ (r u).map Binary.high = u := by
  let r : Evaluation := fun u => (p u).map encode
  refine ⟨r, ⟨?_, ?_⟩, ?_⟩
  · intro u hu _
    have he := (ha u hu).1
    exact image_idempotent he.1 he.2
  · intro u hu _ A h
    exact hd u hu (encode ⁻¹' A) h
  · intro u hu
    unfold r
    rw [Ultrafilter.map_map, Ultrafilter.map_map,
      show Binary.low ∘ encode = lo from funext low_encode,
      show Binary.high ∘ encode = hi from funext high_encode]
    exact (ha u hu).2

/-- One family works on the entire index class, with no restriction
to a cone, and both binary endpoints recover the index itself. -/
theorem LocalIdempotent.numeric_endpoints (h : LocalIdempotent G q X)
    (hg : Rich G) (hs : ShiftClosed G) (hx : X.Infinite)
    (hl : Uniformizes G (endpoint q lo) X) (hh : Uniformizes G (endpoint q hi) X) :
    ∃ r : Evaluation, LocalIdempotent G r univ ∧
      ∀ u ∈ G, (r u).map Binary.low = u ∧ (r u).map Binary.high = u := by
  obtain ⟨Y, hy, hyi, R, hr, hc⟩ := h.low_local.contact hg hl Subset.rfl hx
  obtain ⟨Z, hz, hzi, T, ht, hd⟩ := h.high_local.contact hg hh hy hyi
  obtain ⟨p, ha, hp⟩ := h.align hg hs hzi (hz.trans hy) hr ht
    (fun C hC => hc C (hC.trans hz)) hd
  exact ha.numeric hp

end Idempotent_Ultrafilters.Words
