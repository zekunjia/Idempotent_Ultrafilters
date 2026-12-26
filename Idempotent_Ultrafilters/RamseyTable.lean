module

public import Idempotent_Ultrafilters.TwoInputs
public import Mathlib.Data.Set.Finite.Powerset

/-!
# Fusion of Ramsey decisions for a selector

The Ramsey hypothesis is restricted to the specified selector and its
finite-prefix tests. No Ramsey property is imposed on arbitrary sets of
reals. A finite thinning at each step and a diagonal choice suffice.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

open Set

abbrev Selector := Set ℕ → Set ℕ

/-- All infinite inputs with fixed prefix s and remaining part in W agree
on whether the first point of the remaining part is selected. -/
def Homogeneous (β : Selector) (s W : Set ℕ) : Prop :=
  ∃ b : Prop, ∀ (D : Set ℕ) (i : ℕ), D.Infinite → i ∈ D →
    D ∩ Iio i = s → D ∩ Ici i ⊆ W → (i ∈ β D ↔ b)

def RamseyReads (Y : Set ℕ) (β : Selector) : Prop :=
  ∀ s : Set ℕ, s.Finite → ∀ W : Set ℕ, W ⊆ Y → W.Infinite →
    ∃ B ⊆ W, B.Infinite ∧ Homogeneous β s B

variable {Y : Set ℕ} {β : Selector}

private theorem finite_fusion (hr : RamseyReads Y β) (F : Set (Set ℕ)) (hf : F.Finite)
    (hs : ∀ s ∈ F, s.Finite) {W : Set ℕ} (hw : W ⊆ Y) (hi : W.Infinite) :
    ∃ B ⊆ W, B.Infinite ∧ ∀ s ∈ F, Homogeneous β s B := by
  induction F, hf using Set.Finite.induction_on with
  | empty => exact ⟨W, Subset.rfl, hi, fun _ h => h.elim⟩
  | @insert s F _ _ ih =>
    obtain ⟨A, ha, hai, he⟩ := ih fun t ht => hs t (Or.inr ht)
    obtain ⟨B, hb, hbi, h⟩ := hr s (hs _ (mem_insert _ _)) A (ha.trans hw) hai
    refine ⟨B, hb.trans ha, hbi, ?_⟩
    intro t ht
    rcases ht with rfl | ht
    · exact h
    obtain ⟨b, he⟩ := he t ht
    exact ⟨b, fun D i hi hdi h₁ h₂ => he D i hi hdi h₁ (h₂.trans hb)⟩

private theorem thin_initial (hr : RamseyReads Y β) (m : ℕ)
    {W : Set ℕ} (hw : W ⊆ Y) (hi : W.Infinite) :
    ∃ B ⊆ W, B.Infinite ∧ ∀ s ⊆ Iic m, Homogeneous β s B :=
  finite_fusion hr _ (finite_Iic m).powerset (fun _ hs => (finite_Iic m).subset hs) hw hi

private theorem homogeneous_run (hy : Y.Infinite) (hr : RamseyReads Y β) :
    ∃ (f : ℕ → ℕ) (B : ℕ → Set ℕ), StrictMono f ∧
      (∀ i, f i ∈ Y) ∧ (∀ i j, i ≤ j → f j ∈ B i) ∧
      (∀ s ⊆ Iic 0, Homogeneous β s (B 0)) ∧
      ∀ n, ∀ s ⊆ Iic (f n), Homogeneous β s (B (n+1)) := by
  obtain ⟨W, hw, hi, he⟩ := thin_initial hr 0 Subset.rfl hy
  let Carrier := {A : Set ℕ // A ⊆ Y ∧ A.Infinite}
  have aux (A : Carrier) : ∃ z ∈ A.val, ∃ B : Carrier, B.val ⊆ A.val ∧
      (∀ j ∈ B.val, z < j) ∧ ∀ s ⊆ Iic z, Homogeneous β s B.val := by
    obtain ⟨z, hz⟩ := A.property.2.nonempty
    obtain ⟨B, hb, hbi, hh⟩ := thin_initial hr z (sdiff_subset.trans A.property.1)
      (A.property.2.sdiff (finite_Iic z))
    exact ⟨z, hz, ⟨B, hb.trans (sdiff_subset.trans A.property.1), hbi⟩,
      hb.trans sdiff_subset, fun _ h => lt_of_not_ge (hb h).2, hh⟩
  choose z hz step hstep hgt he' using aux
  let run := Nat.rec (motive := fun _ => Carrier) ⟨W, hw, hi⟩ fun _ A => step A
  have ha : Antitone fun i => (run i).val := antitone_nat_of_succ_le fun _ => hstep _
  exact ⟨fun i => z (run i), fun i => (run i).val,
    strictMono_nat_of_lt_succ fun i => hgt (run i) _ (hz (run (i+1))),
    fun i => (run i).property.1 (hz _), fun _ j h => ha h (hz (run j)),
    he, fun n => he' (run n)⟩

private theorem prefix_bound {f : ℕ → ℕ} (hf : StrictMono f) (n : ℕ)
    {s : Set ℕ} (hs : s ⊆ range f) (hl : s ⊆ Iio (f n)) :
    s ⊆ Iic (Nat.casesOn n 0 f) := by
  intro j hj
  obtain ⟨i, rfl⟩ := hs hj
  have hlt : i < n := hf.lt_iff_lt.mp (hl hj)
  cases n with
  | zero => omega
  | succ n => exact hf.monotone (Nat.le_of_lt_succ hlt)

theorem RamseyReads.table (hr : RamseyReads Y β) (hy : Y.Infinite)
    (hs : ∀ D ⊆ Y, D.Infinite → β D ⊆ D) :
    ∃ Z ⊆ Y, Z.Infinite ∧ ∃ t, ∀ D ⊆ Z, D.Infinite → selected t D = β D := by
  obtain ⟨f, B, hf, hin, hmem, hbase, hstep⟩ := homogeneous_run hy hr
  let Z := range f
  let t : Table := fun s => ∃ D ⊆ Z, D.Infinite ∧ ∃ i ∈ D, D ∩ Iio i = s ∧ i ∈ β D
  have hzy : Z ⊆ Y := range_subset_iff.mpr hin
  have ht (D : Set ℕ) (hd : D ⊆ Z) (n i : ℕ) (h : f n ≤ i) :
      D ∩ Ici i ⊆ B n := by
    rintro j ⟨hj, he⟩
    obtain ⟨k, rfl⟩ := hd hj
    exact hmem n k (hf.le_iff_le.mp (le_trans h he))
  refine ⟨Z, hzy, infinite_range_of_injective hf.injective, t, ?_⟩
  intro D hd hi
  ext i
  constructor
  · rintro ⟨hid, E, hE, hiE, j, hje, he, hj⟩
    obtain ⟨k, rfl⟩ := hd hid
    obtain ⟨l, rfl⟩ := hE hje
    let n := min k l
    have hk := hf.monotone (show n ≤ k from min_le_left k l)
    have hl := hf.monotone (show n ≤ l from min_le_right k l)
    have hl' : D ∩ Iio (f k) ⊆ Iio (f n) := by
      intro m hm
      have h₁ : m < f k := hm.2
      rw [← he] at hm
      have h₂ : m < f l := hm.2
      rw [show n = min k l from rfl, hf.monotone.map_min]
      exact lt_min h₁ h₂
    have hp := prefix_bound hf n (inter_subset_left.trans hd) hl'
    have hmono (m : ℕ) : ∀ s ⊆ Iic (Nat.casesOn m 0 f), Homogeneous β s (B m) := by
      cases m with
      | zero => exact hbase
      | succ m => exact hstep m
    obtain ⟨b, hb⟩ := hmono n _ hp
    exact (hb D _ hi hid rfl (ht D hd n _ hk)).mpr
      ((hb E _ hiE hje he (ht E hE n _ hl)).mp hj)
  · exact fun hi' => ⟨hs D (hd.trans hzy) hi hi', D, hd, hi, i, hs D (hd.trans hzy) hi hi',
      rfl, hi'⟩

end Idempotent_Ultrafilters.Words
