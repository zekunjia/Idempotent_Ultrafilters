module

public import Idempotent_Ultrafilters.RelRegular
public import Idempotent_Ultrafilters.RelRestrict
public import Idempotent_Ultrafilters.RegularRows

/-! # Local constancy from absence of a computing restriction -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set
open Selective (Near fill near_fill)
open scoped symmDiff

variable {M : Set V} {v f : Mixed.Family} {D a x : Set ℕ}

theorem regular_of_no_patch (h : TransitiveZF M) (hv : IsUF M v) (hm : Increasing M f)
    (hn : ∀ D ∈ v, ∀ w ∈ reals M, patchTest M D w f ≠ v) : Regular M v f := by
  intro D hd w mw
  by_contra he
  apply hn D hd w mw
  ext x
  by_cases mx : x ∈ reals M
  · have mt := fill_mem h (hv.subset hd) mw mx
    have hl : ¬ Local M v f (fill D w x) := fun e => he ⟨_,mt,near_fill D w x,e⟩
    constructor
    · rintro ⟨_,hx⟩
      by_contra hs
      apply hl
      refine ⟨D ∩ xᶜ,hv.inter hd ((hv.compl_iff mx).mpr hs),fun y my hy =>
        iff_of_true hx (hm _ mt y my ?_ hx)⟩
      intro i hi
      exact (hy i (fun e => hi.elim (fun t => t.2 e.1) (fun t => e.2 t.1))).mp hi
    · intro hx
      refine ⟨mx,?_⟩
      by_contra hs
      apply hl
      refine ⟨D ∩ x,hv.inter hd hx,fun y my hy =>
        iff_of_false hs (fun hf => hs (hm y my _ mt ?_ hf))⟩
      intro i hi
      by_cases e : i ∈ D ∩ x
      · exact Or.inr ⟨e.2,e.1⟩
      · exact (hy i e).mpr hi
  · exact iff_of_false (fun e => mx e.1) (fun e => mx (hv.subset e))

theorem regular_fill (h : TransitiveZF M) (hv : IsUF M v) (hm : Increasing M f)
    (hn : ∀ D ∈ v, ∀ w ∈ reals M, patchTest M D w f ≠ v)
    (hd : D ∈ v) (ma : a ∈ reals M) : Regular M v (patchTest M D a f) :=
  regular_of_no_patch h hv (hm.patch h (hv.subset hd) ma) (no_subpatch h hv hn hd ma)

theorem Local.lift (hl : Local M v (patchTest M D a f) x)
    (h : TransitiveZF M) (hv : IsUF M v) (hd : D ∈ v) (mx : x ∈ reals M) :
    Local M v f (fill D a x) := by
  obtain ⟨E,he,e⟩ := hl
  refine ⟨D ∩ E,hv.inter hd he,fun y my hy => ?_⟩
  have h1 : Near E x (fill D x y) := by
    intro i hi
    by_cases hi' : i ∈ D
    · have e' := hy i (fun t => hi t.2)
      simpa [fill,hi'] using e'
    · exact near_fill _ _ _ _ hi'
  have h2 : fill D a (fill D x y) = y := by
    ext i
    by_cases hi : i ∈ D
    · simp [fill,hi]
    · simpa [fill,hi] using hy i (fun t => hi t.1)
  have mf := fill_mem h (hv.subset hd) mx my
  have eq := e _ mf h1
  change (_ ∧ fill D a x ∈ f) ↔ (_ ∧ fill D a (fill D x y) ∈ f) at eq
  rwa [and_iff_right mx,and_iff_right mf,h2] at eq

theorem boxed_law (h : TransitiveZF M) (hv : IsUF M v) (Q : Box M v)
    (he : ∀ R : Box M v, R.Inside Q →
      ∃ u ∈ reals M, ∃ w ∈ reals M, R.Has u w ∧ (u ∆ w ∈ f ↔ ¬ (u ∈ f ↔ w ∈ f)))
    {y : Set ℕ} (mx : x ∈ reals M) (my : y ∈ reals M)
    (hx : Local M v (patchTest M Q.D Q.x f) x)
    (hy : Local M v (patchTest M Q.D Q.y f) y)
    (hz : Local M v (patchTest M Q.D (Q.x ∆ Q.y) f) (x ∆ y)) :
    x ∆ y ∈ patchTest M Q.D (Q.x ∆ Q.y) f ↔
      ¬ (x ∈ patchTest M Q.D Q.x f ↔ y ∈ patchTest M Q.D Q.y f) := by
  have mxy := symm_real h mx my
  obtain ⟨D,hd,hD⟩ := hx.lift h hv Q.large mx
  obtain ⟨E,hE,he'⟩ := hy.lift h hv Q.large my
  obtain ⟨F,hF,hf⟩ := hz.lift h hv Q.large mxy
  have md := hv.subset Q.large
  let R : Box M v := ⟨Q.D ∩ (D ∩ (E ∩ F)),hv.inter Q.large (hv.inter hd (hv.inter hE hF)),
    fill Q.D Q.x x,fill Q.D Q.y y,fill_mem h md Q.hx mx,fill_mem h md Q.hy my⟩
  obtain ⟨u,mu,w,mw,⟨hu,hw⟩,eq⟩ := he R ⟨inter_subset_left,near_fill _ _ _,near_fill _ _ _⟩
  have hxy : Near F (fill Q.D (Q.x ∆ Q.y) (x ∆ y)) (u ∆ w) := by
    rw [← Selective.fill_xor]
    exact (hu.xor hw).mono (fun _ t => t.2.2.2)
  simp only [patchTest,mem_ofPred_eq,and_iff_right mxy,and_iff_right mx,and_iff_right my]
  rw [hf _ (symm_real h mu mw) hxy,hD _ mu (hu.mono (fun _ t => t.2.1)),
    he' _ mw (hw.mono (fun _ t => t.2.2.1))]
  exact eq

end Idempotent_Ultrafilters.Universe.Rel
