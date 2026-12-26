module

public import Idempotent_Ultrafilters.RelCharacter
public import Idempotent_Ultrafilters.RelRegularPatch
public import Idempotent_Ultrafilters.RelRestrict

/-!
# Nonconstant affine extensions are ultrafilters

It suffices to witness two different values on internal local points.
This allows choosing ultrafilters only after the nonconstant rows have
been located, without a prior choice of a sequence of affine extensions.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set
open Selective (Near)
open scoped symmDiff

variable {M : Set V} {v f g : Mixed.Family}

/-- The character law is needed only on internal reals. -/
theorem uf_of_character (h : TransitiveZF M) (wg : family g ∈ M)
    (hm : Increasing M g) (ht : univ ∈ g)
    (ha : ∀ x ∈ reals M, ∀ y ∈ reals M, x ∆ y ∈ g ↔ ¬ (x ∈ g ↔ y ∈ g)) :
    IsUF M g := by
  have sub := domain h wg
  have compl (x) (mx : x ∈ reals M) : xᶜ ∈ g ↔ x ∉ g := by
    have e := (ha x mx _ (compl_mem_reals h mx)).mp (by rw [symmDiff_compl_self]; exact ht)
    tauto
  refine ⟨wg,sub,ht,?_,fun a b e => hm _ (sub a) _ b e a,?_,?_⟩
  · exact (compl ∅ (empty_real h)).mp (by simpa)
  · intro x y hx hy
    have mx := sub hx
    have my := sub hy
    have mt := inter_mem_reals h mx my
    by_contra he
    have hd := (ha x mx (x ∩ y) mt).mpr fun e => he (e.mp hx)
    apply (compl y my).mp _ hy
    refine hm _ (symm_real h mx mt) _ (compl_mem_reals h my) ?_ hd
    rintro i (⟨ix,n⟩|⟨ix,n⟩)
    · exact fun iy => n ⟨ix,iy⟩
    · exact (n ix.1).elim
  · intro x mx
    exact or_iff_not_imp_left.mpr (compl x mx).mpr

theorem boxed_ultrafilter (h : TransitiveZF M) (hv : IsUF M v) (Q : Box M v)
    (wf : family f ∈ M) (hm : Increasing M f)
    (hn : ∀ D ∈ v, ∀ w ∈ reals M, patchTest M D w f ≠ v)
    (he : ∀ R : Box M v, R.Inside Q →
      ∃ x ∈ reals M, ∃ y ∈ reals M, R.Has x y ∧ (x ∆ y ∈ f ↔ ¬ (x ∈ f ↔ y ∈ f)))
    {x y : Set ℕ} (mx : x ∈ reals M) (my : y ∈ reals M)
    (hx : Local M v (patchTest M Q.D Q.x f) x)
    (hy : Local M v (patchTest M Q.D Q.x f) y)
    (hd : ¬ (x ∈ patchTest M Q.D Q.x f ↔ y ∈ patchTest M Q.D Q.x f)) :
    ∃ g, IsUF M g ∧ g ≠ v ∧ ∀ z ∈ reals M, Local M v (patchTest M Q.D Q.x f) z →
      (z ∈ patchTest M Q.D Q.x f ↔ z ∈ g) := by
  have md := hv.subset Q.large
  obtain ⟨g,wg,D,d,dep,agree,mono,lin⟩ := regular_character h hv
    (regular_fill h hv hm hn Q.large Q.hx) (regular_fill h hv hm hn Q.large Q.hy)
    (regular_fill h hv hm hn Q.large (symm_real h Q.hx Q.hy))
    (patchTest_mem h md Q.hx wf) (hm.patch h md Q.hx)
    (fun _ mu _ mw => boxed_law h hv Q he mu mw)
  rw [agree x mx hx,agree y my hy] at hd
  have full : univ ∈ g := by
    by_contra e
    exact hd (iff_of_false (fun a => e (mono _ mx _ (univ_real h) (subset_univ _) a))
      (fun b => e (mono _ my _ (univ_real h) (subset_univ _) b)))
  have empty : ∅ ∉ g := fun t => hd (iff_of_true
    (mono _ (empty_real h) _ mx (empty_subset _) t)
    (mono _ (empty_real h) _ my (empty_subset _) t))
  refine ⟨g,uf_of_character h wg mono full ?_,?_,agree⟩
  · intro a ma b mb
    simpa [empty] using lin a ma b mb
  · intro e
    apply empty
    exact (dep D (hv.subset d) ∅ (empty_real h)
      (fun i hi => iff_of_false hi (notMem_empty i))).mp (e.symm ▸ d)

end Idempotent_Ultrafilters.Universe.Rel
