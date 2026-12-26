module

public import Idempotent_Ultrafilters.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq

/-!
# Binary endpoints of additive idempotents

The joint distribution of the least and greatest occupied bits of a free
additive idempotent is an ordered product, with the least bit in the outer
coordinate. The two marginals are free, and the joint map has finite fibres.
-/

@[expose] public section

open Filter

namespace Idempotent_Ultrafilters

variable {q : Ultrafilter ℕ}

/-- An additive idempotent concentrates on the multiples of every positive integer. -/
theorem Idempotent.multiples (hi : Idempotent q) {d : ℕ} (hd : 0 < d) :
    {m : ℕ | d ∣ m} ∈ q := by
  have hm : ∀ᶠ m in q, ∃ i : Fin d, m % d = i.val :=
    Eventually.of_forall fun m => ⟨⟨m % d, Nat.mod_lt _ hd⟩, rfl⟩
  obtain ⟨i, hclass⟩ := Ultrafilter.eventually_exists_iff.mp hm
  have hret : ∀ᶠ n in q, ∀ᶠ m in q, (m + n) % d = i.val :=
    (hi {m | m % d = i.val}).mp hclass
  refine hret.mono fun n hn => ?_
  obtain ⟨m, hm', hmn⟩ := (hclass.and hn).exists
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_left_cancel' m
  rw [Nat.add_zero]
  exact hmn.trans hm'.symm

namespace Binary

/-- Least occupied binary position, with value zero at zero. -/
noncomputable def low (m : ℕ) : ℕ := m.factorization 2

/-- Greatest occupied binary position, with value zero at zero. -/
def high (m : ℕ) : ℕ := Nat.log 2 m

theorem pow_dvd_iff {m i : ℕ} (hm : m ≠ 0) : 2 ^ i ∣ m ↔ i ≤ low m :=
  Nat.prime_two.pow_dvd_iff_le_factorization hm

theorem low_le_high {m : ℕ} (hm : m ≠ 0) : low m ≤ high m :=
  Nat.le_log_of_pow_le (by decide)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) ((pow_dvd_iff hm).mpr le_rfl))

theorem high_fibre_finite (i : ℕ) : {m | high m = i}.Finite := by
  refine (Set.finite_Iio (2 ^ (i + 1) : ℕ)).subset ?_
  intro m hm
  change high m = i at hm
  subst i
  exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) m

/-- Adding a positive multiple of the next power of two creates no carry
between the binary supports. -/
theorem split_add {t m : ℕ} (hm : m ≠ 0) (ht : t ≠ 0)
    (hd : 2 ^ (high m + 1) ∣ t) :
    low (t + m) = low m ∧ high (t + m) = high t := by
  have htm : t + m ≠ 0 := by omega
  have hlo := low_le_high hm
  have hdvd := fun {i : ℕ} (h : i ≤ high m + 1) => (Nat.pow_dvd_pow 2 h).trans hd
  constructor
  · apply le_antisymm
    · by_contra! h
      have hlarge : 2 ^ (low m + 1) ∣ t + m := (pow_dvd_iff htm).mpr h
      have hbad := (Nat.dvd_add_right (hdvd (Nat.succ_le_succ hlo))).mp hlarge
      exact Nat.not_succ_le_self _ ((pow_dvd_iff hm).mp hbad)
    · exact (pow_dvd_iff htm).mp
        (Nat.dvd_add (hdvd (by omega)) ((pow_dvd_iff hm).mpr le_rfl))
  · have hb : high m + 1 ≤ high t := ((pow_dvd_iff ht).mp hd).trans (low_le_high ht)
    have hpow : t < 2 ^ (high t + 1) := Nat.lt_pow_succ_log_self (by decide) t
    have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt hpow)
      (Nat.dvd_sub (Nat.pow_dvd_pow 2 (le_trans hb (Nat.le_succ _))) hd)
    have hsmall : m < 2 ^ (high m + 1) := Nat.lt_pow_succ_log_self (by decide) m
    exact Nat.log_eq_of_pow_le_of_lt_pow
      ((Nat.pow_log_le_self 2 ht).trans (Nat.le_add_right _ _)) (by omega)

private theorem nonzero (hf : Free q) : ∀ᶠ n in q, n ≠ 0 :=
  Ultrafilter.compl_mem_iff_notMem.mpr (hf 0)

private theorem eventually_above (hf : Free q) (hi : Idempotent q) (k : ℕ) :
    ∀ᶠ m in q, k < low m ∧ k < high m := by
  have h : ∀ᶠ m in q, 2 ^ (k + 1) ∣ m := hi.multiples (Nat.pow_pos (by decide))
  refine ((nonzero hf).and h).mono fun m ⟨hm, hd⟩ => ?_
  have hk := (pow_dvd_iff hm).mp hd
  exact ⟨hk, hk.trans (low_le_high hm)⟩

theorem low_free (hf : Free q) (hi : Idempotent q) : Free (q.map low) := by
  intro k hk
  have h : ∀ᶠ m in q, low m = k := hk
  obtain ⟨m, heq, hlt, _⟩ := (h.and (eventually_above hf hi k)).exists
  exact hlt.ne heq.symm

theorem high_free (hf : Free q) (hi : Idempotent q) : Free (q.map high) := by
  intro k hk
  have h : ∀ᶠ m in q, high m = k := hk
  obtain ⟨m, heq, _, hlt⟩ := (h.and (eventually_above hf hi k)).exists
  exact hlt.ne heq.symm

/-- The order of the two coordinates matters: the inner variable occupies
the higher bits of a sum on a large set of summands. -/
theorem split_product (hf : Free q) (hi : Idempotent q) (R : Set (ℕ × ℕ)) :
    Product (q.map low) (q.map high) R ↔ {m | (low m, high m) ∈ R} ∈ q := by
  rw [hi {m | (low m, high m) ∈ R}]
  change (∀ᶠ m in q, ∀ᶠ t in q, (low m, high t) ∈ R) ↔
    ∀ᶠ m in q, ∀ᶠ t in q, (low (t + m), high (t + m)) ∈ R
  refine eventually_congr ((nonzero hf).mono fun m hm => ?_)
  have h : ∀ᶠ t in q, 2 ^ (high m + 1) ∣ t := hi.multiples (Nat.pow_pos (by decide))
  refine eventually_congr (((nonzero hf).and h).mono fun t ⟨ht, hd⟩ => ?_)
  obtain ⟨hl, hh⟩ := split_add hm ht hd
  rw [hl, hh]

/-- Coding the endpoints by any pairing bijection gives a finite-to-one map. -/
noncomputable def code (e : ℕ ≃ ℕ × ℕ) (m : ℕ) : ℕ := e.symm (low m, high m)

theorem code_finite (e : ℕ ≃ ℕ × ℕ) (n : ℕ) : {m | code e m = n}.Finite := by
  refine (high_fibre_finite (e n).2).subset ?_
  intro m hm
  have h : (low m, high m) = e n := e.symm_apply_eq.mp hm
  have hs := congrArg Prod.snd h
  exact hs

theorem code_mem (hf : Free q) (hi : Idempotent q) (e : ℕ ≃ ℕ × ℕ) (A : Set ℕ) :
    A ∈ q.map (code e) ↔ Product (q.map low) (q.map high) (e '' A) := by
  rw [split_product hf hi, Ultrafilter.mem_map]
  suffices code e ⁻¹' A = {m | (low m, high m) ∈ e '' A} by rw [this]
  ext m
  change e.symm (low m, high m) ∈ A ↔ (low m, high m) ∈ e '' A
  exact ⟨fun h => ⟨code e m, h, e.apply_symm_apply _⟩,
    fun ⟨n, h, he⟩ => (e.symm_apply_eq.mpr he.symm).symm ▸ h⟩

end Binary

theorem binary_product (hf : Free q) (hi : Idempotent q) :
    ∃ (V W : Ultrafilter ℕ) (f : ℕ → ℕ × ℕ), Free V ∧ Free W ∧
      ∀ R : Set (ℕ × ℕ), Product V W R ↔ f ⁻¹' R ∈ q :=
  ⟨q.map Binary.low, q.map Binary.high, fun m => (Binary.low m, Binary.high m),
   Binary.low_free hf hi, Binary.high_free hf hi, Binary.split_product hf hi⟩

end Idempotent_Ultrafilters
