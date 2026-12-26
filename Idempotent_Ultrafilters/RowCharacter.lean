module

public import Idempotent_Ultrafilters.SelectivePlay
public import Idempotent_Ultrafilters.Character

/-!
# Extending a local character identity

Regularity means that points of local constancy occur in every cell.
An identity on triples of such points forces a common scale on which the
first two tests have well-defined cell values. The third test need not be
extended: each local point in a sum cell can be split into a local point in
each of the two summand cells.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Set Filter
open scoped symmDiff

variable {v : UF} {a b c : Test} {D : Mask}

private def Stable (v : UF) (a : Test) (D : Mask) : Prop :=
  ∀ x y, Near D x y → Local v a x → Local v a y → (a x ↔ a y)

private theorem stable_cell (hb : Regular v b) (hc : Regular v c)
    (he : ∀ x y, Local v a x → Local v b y → Local v c (x ∆ y) →
      (c (x ∆ y) ↔ ¬ (a x ↔ b y))) :
    ∃ D ∈ v, Stable v a D := by
  obtain ⟨u, _, hu⟩ := hb univ univ_mem ∅
  obtain ⟨D, hd, hdu⟩ := hu.transport
  refine ⟨D, hd, ?_⟩
  intro x y hxy hx hy
  obtain ⟨z, hz, hcz⟩ := hc D hd (x ∆ u)
  have aux (t : Mask) (ht : Local v a t) (e : Near D t x) :
      c z ↔ ¬ (a t ↔ b u) := by
    have htu := (Near.refl D t).xor ((e.xor (Near.refl D u)).trans hz)
    rw [symmDiff_symmDiff_cancel_left] at htu
    obtain ⟨hl, eq⟩ := hdu _ htu
    have hs : Local v c (t ∆ (t ∆ z)) := by rwa [symmDiff_symmDiff_cancel_left]
    have h := he t _ ht hl hs
    rwa [symmDiff_symmDiff_cancel_left, ← eq] at h
  have h := (aux x hx (Near.refl D x)).symm.trans (aux y hy hxy.symm)
  by_cases e : b u <;> simp [e] at h <;> tauto

private def value (v : UF) (a : Test) (D x : Mask) : Prop :=
  ∃ y, Near D x y ∧ Local v a y ∧ a y

private theorem value_near (v : UF) (a : Test) {x y : Mask} (h : Near D x y) :
    value v a D x ↔ value v a D y := by
  constructor
  · rintro ⟨z, hz, hl⟩
    exact ⟨z, h.symm.trans hz, hl⟩
  · rintro ⟨z, hz, hl⟩
    exact ⟨z, h.trans hz, hl⟩

private theorem Stable.local_value (h : Stable v a D) {x y : Mask}
    (hn : Near D x y) (hl : Local v a y) : a y ↔ value v a D x := by
  refine ⟨fun hy => ⟨y, hn, hl, hy⟩, ?_⟩
  rintro ⟨z, hz, hlz, ha⟩
  exact (h y z (hn.symm.trans hz) hl hlz).mpr ha

private theorem split_local (ha : Regular v a) (hb : Regular v b) (hd : D ∈ v)
    (x z : Mask) : ∃ t, Near D x t ∧ Local v a t ∧ Local v b (t ∆ z) := by
  obtain ⟨u, hu, htu⟩ := ha D hd x
  obtain ⟨E, he, hs⟩ := htu.transport
  obtain ⟨w, hw, hbw⟩ := hb (D ∩ E) (inter_mem hd he) (u ∆ z)
  have ht := hw.xor (.refl (D ∩ E) z)
  rw [symmDiff_symmDiff_cancel_right] at ht
  refine ⟨w ∆ z, hu.trans (ht.mono inter_subset_left),
    (hs _ (ht.mono inter_subset_right)).1, ?_⟩
  rwa [symmDiff_symmDiff_cancel_right]

private theorem monotone_value (ha : Regular v a) (hd : D ∈ v)
    (hs : Stable v a D) (hm : Monotone a) : Monotone (value v a D) := by
  intro x y hxy
  obtain ⟨u, hu, hlu⟩ := ha D hd x
  obtain ⟨E, he, hE⟩ := hlu.transport
  obtain ⟨z, hz, hlz⟩ := ha (D ∩ E) (inter_mem hd he) (fill D y u)
  have hyz := (near_fill D y u).trans (hz.mono inter_subset_left)
  have huw : Near E u (fill D x z) := by
    intro i hi
    by_cases e : i ∈ D
    · have h := hz i (fun h => hi h.2)
      simpa [fill, e] using h
    · simpa [fill, e] using (hu i e).symm
  have hsub : fill D x z ⊆ z := by
    rintro i (⟨ix, h⟩ | ⟨iz, _⟩)
    · exact (hyz i h).mp (hxy ix)
    · exact iz
  rw [← hs.local_value (near_fill D x z) (hE _ huw).1, ← hs.local_value hyz hlz]
  exact hm hsub

private theorem value_add (ha : Regular v a) (hb : Regular v b) (hd : D ∈ v)
    (sa : Stable v a D) (sb : Stable v b D)
    (he : ∀ x y, Local v a x → Local v b y → Local v c (x ∆ y) →
      (c (x ∆ y) ↔ ¬ (a x ↔ b y)))
    {x y z : Mask} (hn : Near D (x ∆ y) z) (hl : Local v c z) :
    c z ↔ ¬ (value v a D x ↔ value v b D y) := by
  obtain ⟨t, ht, hat, hbt⟩ := split_local ha hb hd x z
  have hyt := ht.xor hn
  rw [symmDiff_symmDiff_cancel_left] at hyt
  have h := he _ _ hat hbt (by rwa [symmDiff_symmDiff_cancel_left])
  rwa [symmDiff_symmDiff_cancel_left, sa.local_value ht hat, sb.local_value hyt hbt] at h

private theorem cancel_affine {X Y Z O P Q : Prop}
    (h₁ : (¬ (X ↔ P)) ↔ ¬ (Z ↔ Q)) (h₂ : (¬ (O ↔ P)) ↔ ¬ (Y ↔ Q)) :
    (¬ (Z ↔ O)) ↔ ¬ (X ↔ Y) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq] at h₁ h₂ <;> tauto

/-- Extend the first test from its points of local constancy to a monotone
affine character constant on the cells of a single large mask. -/
theorem regular_character {v : UF} {a b c : Test}
    (ha : Regular v a) (hb : Regular v b) (hc : Regular v c) (hm : Monotone a)
    (he : ∀ x y, Local v a x → Local v b y → Local v c (x ∆ y) →
      (c (x ∆ y) ↔ ¬ (a x ↔ b y))) :
    ∃ (g : Test) (D : Mask), D ∈ v ∧ (∀ x y, Near D x y → (g x ↔ g y)) ∧
      (∀ x, Local v a x → (a x ↔ g x)) ∧ Monotone g ∧
      (∀ x y, (¬ (g (x ∆ y) ↔ g ∅)) ↔ ¬ (g x ↔ g y)) := by
  obtain ⟨E, he', heA⟩ := stable_cell hb hc he
  obtain ⟨F, hf, hfB⟩ := stable_cell (a := b) ha hc (by
    intro y x hy hx hz
    rw [symmDiff_comm] at hz ⊢
    exact (he x y hx hy hz).trans (not_congr iff_comm))
  let D := E ∩ F
  have hd : D ∈ v := inter_mem he' hf
  have sa : Stable v a D := fun x y h => heA x y (h.mono inter_subset_left)
  have sb : Stable v b D := fun x y h => hfB x y (h.mono inter_subset_right)
  refine ⟨value v a D, D, hd, fun _ _ => value_near v a,
    fun x => sa.local_value (Near.refl D x), monotone_value ha hd sa hm, ?_⟩
  intro x y
  obtain ⟨z, hz, hcz⟩ := hc D hd (x ∆ y)
  obtain ⟨w, hw, hcw⟩ := hc D hd y
  have aux (u t r : Mask) := value_add ha hb hd sa sb he (x := u) (y := t) (z := r)
  have h₁ := (aux x y z hz hcz).symm.trans
    (aux (x ∆ y) ∅ z (by rwa [show (∅ : Mask) = ⊥ from rfl, symmDiff_bot]) hcz)
  have h₂ := (aux ∅ y w (by rwa [show (∅ : Mask) = ⊥ from rfl, bot_symmDiff]) hcw).symm.trans
    (aux y ∅ w (by rwa [show (∅ : Mask) = ⊥ from rfl, symmDiff_bot]) hcw)
  exact cancel_affine h₁ h₂

end Idempotent_Ultrafilters.Selective
