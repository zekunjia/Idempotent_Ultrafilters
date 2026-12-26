module

public import Idempotent_Ultrafilters.RelRegular
public import Idempotent_Ultrafilters.RelFill

/-!
# Extending a local character identity on internal reals

A single mask suffices to make the local parts of two tests constant
on each cell. The resulting extensions respect the affine identity,
and the extension obtained from an increasing test is increasing.
The defining cell value uses only internal real quantifiers.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set
open Selective (Near fill near_fill)
open scoped symmDiff

variable {M : Set V} {v a b c : Mixed.Family} {D : Set ℕ}

private def CellStable (M : Set V) (v a : Mixed.Family) (D : Set ℕ) : Prop :=
  ∀ x ∈ reals M, ∀ y ∈ reals M, Near D x y → Local M v a x → Local M v a y →
    (x ∈ a ↔ y ∈ a)

private theorem stable_cell (h : TransitiveZF M) (hv : IsUF M v)
    (hb : Regular M v b) (hc : Regular M v c)
    (he : ∀ x ∈ reals M, ∀ y ∈ reals M, Local M v a x → Local M v b y →
      Local M v c (x ∆ y) → (x ∆ y ∈ c ↔ ¬ (x ∈ a ↔ y ∈ b))) :
    ∃ D ∈ v, CellStable M v a D := by
  obtain ⟨u,mu,_,hu⟩ := hb univ hv.univ ∅ (empty_real h)
  obtain ⟨D,hd,hdu⟩ := hu.transport
  refine ⟨D,hd,?_⟩
  intro x mx y my hxy hx hy
  obtain ⟨z,mz,hz,hcz⟩ := hc D hd (x ∆ u) (symm_real h mx mu)
  have aux (t : Set ℕ) (mt : t ∈ reals M) (ht : Local M v a t) (e : Near D t x) :
      z ∈ c ↔ ¬ (t ∈ a ↔ u ∈ b) := by
    have htu := (Near.refl D t).xor ((e.xor (Near.refl D u)).trans hz)
    rw [symmDiff_symmDiff_cancel_left] at htu
    have mtz := symm_real h mt mz
    obtain ⟨hl,eq⟩ := hdu _ mtz htu
    have hs : Local M v c (t ∆ (t ∆ z)) := by rwa [symmDiff_symmDiff_cancel_left]
    have e' := he t mt _ mtz ht hl hs
    rwa [symmDiff_symmDiff_cancel_left,← eq] at e'
  have e := (aux x mx hx (Near.refl D x)).symm.trans (aux y my hy hxy.symm)
  by_cases k : u ∈ b <;> simp [k] at e <;> tauto

private def cellValue (M : Set V) (v a : Mixed.Family) (D : Set ℕ) : Mixed.Family :=
  {x ∈ reals M | ∃ y ∈ reals M, Near D x y ∧ Local M v a y ∧ y ∈ a}

private theorem cellValue_mem (h : TransitiveZF M) (hv : IsUF M v) (hd : D ∈ v)
    (wa : family a ∈ M) : family (cellValue M v a D) ∈ M := by
  apply byRule h
  apply exReal h
  have d : RealTerm M (fun _ : Env 2 => D) := Term.param (hv.subset hd)
  have t : Term M (fun _ : Env 2 => family a) := Term.param wa
  have x := ((first M 0).toReal h).weaken
  have y := (first M 1).toReal h
  exact (near_def h d x y).and
    ((local_def h hv t y).and ((y.mem t).congr fun _ _ => mem_family))

private theorem cellValue_near {x y : Set ℕ} (mx : x ∈ reals M) (my : y ∈ reals M)
    (n : Near D x y) : x ∈ cellValue M v a D ↔ y ∈ cellValue M v a D := by
  constructor
  · rintro ⟨_,z,mz,hz,hl⟩
    exact ⟨my,z,mz,n.symm.trans hz,hl⟩
  · rintro ⟨_,z,mz,hz,hl⟩
    exact ⟨mx,z,mz,n.trans hz,hl⟩

private theorem CellStable.local_value (s : CellStable M v a D) {x y : Set ℕ}
    (mx : x ∈ reals M) (my : y ∈ reals M) (n : Near D x y) (hl : Local M v a y) :
    y ∈ a ↔ x ∈ cellValue M v a D := by
  refine ⟨fun hy => ⟨mx,y,my,n,hl,hy⟩,?_⟩
  rintro ⟨_,z,mz,hz,hlz,ha⟩
  exact (s y my z mz (n.symm.trans hz) hl hlz).mpr ha

private theorem split_local (h : TransitiveZF M) (hv : IsUF M v)
    (ha : Regular M v a) (hb : Regular M v b) (hd : D ∈ v)
    {x z : Set ℕ} (mx : x ∈ reals M) (mz : z ∈ reals M) :
    ∃ t ∈ reals M, Near D x t ∧ Local M v a t ∧ Local M v b (t ∆ z) := by
  obtain ⟨u,mu,hu,htu⟩ := ha D hd x mx
  obtain ⟨E,he,hs⟩ := htu.transport
  obtain ⟨w,mw,hw,hbw⟩ := hb (D ∩ E) (hv.inter hd he) (u ∆ z) (symm_real h mu mz)
  have ht := hw.xor (.refl (D ∩ E) z)
  rw [symmDiff_symmDiff_cancel_right] at ht
  have mt := symm_real h mw mz
  refine ⟨w ∆ z,mt,hu.trans (ht.mono inter_subset_left),
    (hs _ mt (ht.mono inter_subset_right)).1,?_⟩
  rwa [symmDiff_symmDiff_cancel_right]

private theorem increasing_value (h : TransitiveZF M) (hv : IsUF M v)
    (ha : Regular M v a) (hd : D ∈ v) (hs : CellStable M v a D) (hm : Increasing M a) :
    Increasing M (cellValue M v a D) := by
  intro x mx y my hxy
  obtain ⟨u,mu,hu,hlu⟩ := ha D hd x mx
  obtain ⟨E,he,hE⟩ := hlu.transport
  have md := hv.subset hd
  obtain ⟨z,mz,hz,hlz⟩ := ha (D ∩ E) (hv.inter hd he) (fill D y u) (fill_mem h md my mu)
  have hyz := (near_fill D y u).trans (hz.mono inter_subset_left)
  have huw : Near E u (fill D x z) := by
    intro i hi
    by_cases e : i ∈ D
    · have e' := hz i (fun t => hi t.2)
      simpa [fill,e] using e'
    · simpa [fill,e] using (hu i e).symm
  have hsub : fill D x z ⊆ z := by
    rintro i (⟨ix,e⟩ | ⟨iz,_⟩)
    · exact (hyz i e).mp (hxy ix)
    · exact iz
  have mw := fill_mem h md mx mz
  rw [← hs.local_value mx mw (near_fill D x z) (hE _ mw huw).1,
    ← hs.local_value my mz hyz hlz]
  exact hm _ mw _ mz hsub

private theorem value_add (h : TransitiveZF M) (hv : IsUF M v)
    (ha : Regular M v a) (hb : Regular M v b) (hd : D ∈ v)
    (sa : CellStable M v a D) (sb : CellStable M v b D)
    (he : ∀ x ∈ reals M, ∀ y ∈ reals M, Local M v a x → Local M v b y →
      Local M v c (x ∆ y) → (x ∆ y ∈ c ↔ ¬ (x ∈ a ↔ y ∈ b)))
    {x y z : Set ℕ} (mx : x ∈ reals M) (my : y ∈ reals M) (mz : z ∈ reals M)
    (hn : Near D (x ∆ y) z) (hl : Local M v c z) :
    z ∈ c ↔ ¬ (x ∈ cellValue M v a D ↔ y ∈ cellValue M v b D) := by
  obtain ⟨t,mt,ht,hat,hbt⟩ := split_local h hv ha hb hd mx mz
  have hyt := ht.xor hn
  rw [symmDiff_symmDiff_cancel_left] at hyt
  have mtz := symm_real h mt mz
  have e := he _ mt _ mtz hat hbt (by rwa [symmDiff_symmDiff_cancel_left])
  rwa [symmDiff_symmDiff_cancel_left,sa.local_value mx mt ht hat,
    sb.local_value my mtz hyt hbt] at e

theorem regular_character (h : TransitiveZF M) (hv : IsUF M v)
    (ha : Regular M v a) (hb : Regular M v b) (hc : Regular M v c)
    (wa : family a ∈ M) (hm : Increasing M a)
    (he : ∀ x ∈ reals M, ∀ y ∈ reals M, Local M v a x → Local M v b y →
      Local M v c (x ∆ y) → (x ∆ y ∈ c ↔ ¬ (x ∈ a ↔ y ∈ b))) :
    ∃ g, family g ∈ M ∧ ∃ D ∈ v,
      (∀ x ∈ reals M, ∀ y ∈ reals M, Near D x y → (x ∈ g ↔ y ∈ g)) ∧
      (∀ x ∈ reals M, Local M v a x → (x ∈ a ↔ x ∈ g)) ∧ Increasing M g ∧
      (∀ x ∈ reals M, ∀ y ∈ reals M, (¬ (x ∆ y ∈ g ↔ ∅ ∈ g)) ↔ ¬ (x ∈ g ↔ y ∈ g)) := by
  obtain ⟨E,he',heA⟩ := stable_cell h hv hb hc he
  obtain ⟨F,hf,hfB⟩ := stable_cell (a := b) h hv ha hc (by
    intro y my x mx hy hx hz
    rw [symmDiff_comm] at hz ⊢
    exact (he x mx y my hx hy hz).trans (not_congr iff_comm))
  let D := E ∩ F
  have hd : D ∈ v := hv.inter he' hf
  have sa : CellStable M v a D := fun x mx y my n => heA x mx y my (n.mono inter_subset_left)
  have sb : CellStable M v b D := fun x mx y my n => hfB x mx y my (n.mono inter_subset_right)
  refine ⟨cellValue M v a D,cellValue_mem h hv hd wa,D,hd,
    fun _ mx _ my => cellValue_near mx my,fun x mx => sa.local_value mx mx (Near.refl D x),
    increasing_value h hv ha hd sa hm,?_⟩
  intro x mx y my
  have mxy := symm_real h mx my
  have m0 := empty_real h
  obtain ⟨z,mz,hz,hcz⟩ := hc D hd (x ∆ y) mxy
  obtain ⟨w,mw,hw,hcw⟩ := hc D hd y my
  have aux (u t r : Set ℕ) := value_add h hv ha hb hd sa sb he (x := u) (y := t) (z := r)
  have h₁ := (aux x y z mx my mz hz hcz).symm.trans
    (aux (x ∆ y) ∅ z mxy m0 mz (by rwa [show (∅ : Set ℕ) = ⊥ from rfl,symmDiff_bot]) hcz)
  have h₂ := (aux ∅ y w m0 my mw (by rwa [show (∅ : Set ℕ) = ⊥ from rfl,bot_symmDiff]) hcw).symm.trans
    (aux y ∅ w my m0 mw (by rwa [show (∅ : Set ℕ) = ⊥ from rfl,symmDiff_bot]) hcw)
  clear * - h₁ h₂
  by_cases hp : y ∈ cellValue M v b D <;> by_cases hq : ∅ ∈ cellValue M v b D <;>
    simp [hp,hq] at h₁ h₂ <;> tauto

end Idempotent_Ultrafilters.Universe.Rel
