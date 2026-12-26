module

public import Idempotent_Ultrafilters.RelPairedCode
public import Idempotent_Ultrafilters.RelFront
public import Idempotent_Ultrafilters.RelRegularPatch

/-! # Recovering the computed test from local agreement -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

open Selective (fill)

private theorem bounds (h : TransitiveZF M) (hv : IsUF M v) (hr : IsUF M r)
    (hm : Increasing M u) (reg : Regular M v u)
    (he : ∀ x ∈ reals M, Local M v u x → (x ∈ u ↔ x ∈ r))
    {E a z : Set ℕ} (hE : E ∈ r) (hD : Eᶜ ∈ v) (ma : a ∈ reals M) (mz : z ∈ reals M) :
    (a ∈ r → z ∈ v → fill Eᶜ a z ∈ u) ∧ (a ∉ r → z ∉ v → fill Eᶜ a z ∉ u) := by
  let t := fill Eᶜ a z
  have mt := fill_mem h (hv.subset hD) ma mz
  constructor
  · intro ha hz
    obtain ⟨y,my,hy,hl⟩ := reg _ (hv.inter hD hz) t mt
    have hym : y ∈ r := by
      refine hr.upward (hr.inter ha hE) my fun i hi => ?_
      exact (hy i (fun hn => hn.1 hi.2)).mp (.inl ⟨hi.1,fun hn => hn hi.2⟩)
    refine hm _ my _ mt ?_ ((he y my hl).mpr hym)
    intro i hi
    by_cases hi' : i ∈ Eᶜ ∩ z
    · exact .inr ⟨hi'.2,hi'.1⟩
    · exact (hy i hi').mpr hi
  · intro ha hz ht
    obtain ⟨y,my,hy,hl⟩ := reg _ (hv.inter hD ((hv.compl_iff mz).mpr hz)) t mt
    have hs : t ⊆ y := by
      intro i hi
      apply (hy i ?_).mp hi
      exact fun b => hi.elim (fun a => a.2 b.1) (fun a => b.2 a.1)
    have hym := (he y my hl).mp (hm _ mt _ my hs ht)
    refine ha (hr.upward (hr.inter hym hE) ma fun i hi => ?_)
    have b := (hy i (fun hn => hn.1 hi.2)).mpr hi.1
    exact b.elim And.left (fun e => (e.2 hi.2).elim)

/-- Pair opposite assignments on a separating set. Failure to find such a
pair for a positive input would make the corresponding patch equal to the
limit, which is excluded by minimality. -/
theorem regenerate (h : TransitiveZF M) (hc : InternalChoice M)
    (hp : SelectiveOn M p) (wp : family p ∈ M)
    (hg : Computed M p u) (hv : IsUF M v) (hr : IsUF M r) (hne : r ≠ v)
    (hn : ∀ D ∈ v, ∀ w ∈ reals M, patchTest M D w u ≠ v)
    (he : ∀ x ∈ reals M, Local M v u x → (x ∈ u ↔ x ∈ r)) :
    Computed M p r := by
  obtain ⟨E,hE,hD⟩ := hr.separate hv hne
  have md := hv.subset hD
  have hm := hg.increasing h hp.1
  have reg := regular_of_no_patch h hv hm hn
  obtain ⟨c,wc,ec⟩ := hg.cube h hc hp wp
  obtain ⟨b,wb,eb⟩ := paired_code h (hc.dependentChoice h) hp.1 wp wc md
  apply of_cube h hc hp wp hr wb
  intro a ma
  have bd := fun {z} (mz : z ∈ reals M) => bounds h hv hr hm reg he hE hD ma mz
  constructor
  · intro ha
    have pair : ∃ z ∈ reals M, fill Eᶜ a z ∈ u ∧ fill Eᶜ a zᶜ ∈ u := by
      by_contra he'
      apply hn _ hD _ ma
      ext z
      constructor
      · rintro ⟨mz,hz⟩
        by_contra hz'
        exact he' ⟨z,mz,hz,(bd (compl_mem_reals h mz)).1 ha ((hv.compl_iff mz).mpr hz')⟩
      · exact fun hz => ⟨hv.subset hz,(bd (hv.subset hz)).1 ha hz⟩
    obtain ⟨z,mz,hz,hz'⟩ := pair
    obtain ⟨X,hx,ex⟩ := (ec _ (fill_mem h md ma mz)).mp hz
    obtain ⟨Y,hy,ey⟩ := (ec _ (fill_mem h md ma (compl_mem_reals h mz))).mp hz'
    have hxy := hp.1.inter hx hy
    exact ⟨_,hxy,(eb a ma _ (hp.1.subset hxy)).mpr
      ⟨z,mz,ex.mono Subset.rfl inter_subset_left,ey.mono Subset.rfl inter_subset_right⟩⟩
  · rintro ⟨X,hx,ex⟩
    obtain ⟨z,mz,ha,hb⟩ := (eb a ma _ (hp.1.subset hx)).mp ex
    by_contra he'
    by_cases hz : z ∈ v
    · have mc := compl_mem_reals h mz
      exact (bd mc).2 he' (fun e => (hv.compl_iff mz).mp e hz)
        ((ec _ (fill_mem h md ma mc)).mpr ⟨_,hx,hb⟩)
    · exact (bd mz).2 he' hz ((ec _ (fill_mem h md ma mz)).mpr ⟨_,hx,ha⟩)

end Idempotent_Ultrafilters.Universe.Rel
