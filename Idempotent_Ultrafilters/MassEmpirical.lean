module

public import Idempotent_Ultrafilters.UniverseFiniteSize
public import Idempotent_Ultrafilters.MassCut
public import Idempotent_Ultrafilters.UniverseSetTerms

/-! # Empirical frequencies on sets in a transitive universe

The charge is normalized on nonempty finite samples. The same formula
is total on arbitrary parameters, returning zero when the denominator
vanishes. Its rational comparisons are uniform internal predicates.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName

variable {M : Set V} {X A B : V}

noncomputable def frequency (X A : V) : ℝ :=
  (vsize (X ∩ A) : ℝ) / (vsize X : ℝ)

theorem frequency_nonneg (X A : V) : 0 ≤ frequency X A := by
  unfold frequency
  positivity

theorem frequency_of_zero (A : V) (e : vsize X = 0) : frequency X A = 0 := by
  simp only [frequency,e,Nat.cast_zero,div_zero]

@[simp] theorem frequency_empty (X : V) : frequency X ∅ = 0 := by
  have e : X ∩ ∅ = (∅ : V) := by ext; simp
  simp [frequency,e]

theorem frequency_self (hx : FiniteV X) (hne : ∃ z, z ∈ X) : frequency X X = 1 := by
  have e : X ∩ X = X := by ext; simp
  rw [frequency,e]
  exact div_self (Nat.cast_ne_zero.mpr (vsize_pos hx hne).ne')

theorem frequency_mono (X : V) (sub : A ⊆ B) : frequency X A ≤ frequency X B := by
  by_cases hx : FiniteV X
  · have hb : FiniteV (X ∩ B) := hx.subset fun _ e => (ZFSet.mem_inter.mp e).1
    have e : X ∩ A ⊆ X ∩ B := by
      intro z hz
      obtain ⟨x,a⟩ := ZFSet.mem_inter.mp hz
      exact ZFSet.mem_inter.mpr ⟨x,sub a⟩
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (vsize_mono hb e)) (Nat.cast_nonneg _)
  rw [frequency_of_zero _ (vsize_infinite hx)]
  exact frequency_nonneg _ _

theorem frequency_le_one (X A : V) : frequency X A ≤ 1 := by
  by_cases hx : FiniteV X
  · by_cases he : vsize X = 0
    · rw [frequency_of_zero _ he]
      exact zero_le_one
    have sub : X ∩ A ⊆ X := fun _ hz => (ZFSet.mem_inter.mp hz).1
    exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero he : (0 : ℝ) < vsize X)).mpr
      (Nat.cast_le.mpr (vsize_mono hx sub))
  rw [frequency_of_zero _ (vsize_infinite hx)]
  exact zero_le_one

theorem frequency_union (hx : FiniteV X) (dis : ∀ z ∈ A, z ∉ B) :
    frequency X (A ∪ B) = frequency X A + frequency X B := by
  have e : X ∩ (A ∪ B) = (X ∩ A) ∪ (X ∩ B) := by
    ext
    simp only [ZFSet.mem_inter,ZFSet.mem_union,and_or_left]
  have fin (Y : V) : FiniteV (X ∩ Y) := hx.subset fun _ hz => (ZFSet.mem_inter.mp hz).1
  have d : ∀ z ∈ X ∩ A, z ∉ X ∩ B :=
    fun z ha hb => dis z (ZFSet.mem_inter.mp ha).2 (ZFSet.mem_inter.mp hb).2
  unfold frequency
  rw [e,vsize_union (fin A) (fin B) d,Nat.cast_add,add_div]

theorem frac_lt_frequency {i j : ℕ} :
    frac i j < frequency X A ↔
      0 < vsize X ∧ i * vsize X < vsize (X ∩ A) * (j+1) := by
  by_cases e : vsize X = 0
  · rw [frequency_of_zero A e,e]
    have p : 0 ≤ frac i j := by unfold frac; positivity
    simp only [not_lt.mpr p,lt_self_iff_false,false_and]
  have pos := Nat.pos_of_ne_zero e
  rw [and_iff_right pos,frac,frequency,div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast

theorem frequency_cut (h : TransitiveZF M) {k : ℕ} {x a : Env k → V}
    (hx : Term M x) (ha : Term M a) : Cut M (fun v => frequency (x v) (a v)) where
  nonneg _ _ := frequency_nonneg _ _
  lower σ _ _ hi hj := by
    have den := vsize_term h (hx.reindex σ)
    have num := vsize_term h ((hx.reindex σ).intersection (ha.reindex σ) h)
    have cmp := (times h hi den).mem (times h num (Number.succ hj h))
    exact (((Term.param (nat_mem_model h 0)).mem den).and cmp).congr fun _ _ =>
      (and_congr nat_mem nat_mem).trans frac_lt_frequency.symm

end Idempotent_Ultrafilters.Universe.Mass
