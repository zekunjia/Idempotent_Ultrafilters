module

public import Idempotent_Ultrafilters.RelAffineChoice
public import Idempotent_Ultrafilters.RelAffineLimit

/-! # Extracting ultrafilter rows on one rectangle -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set
open scoped symmDiff

variable {M : Set V} {p v : Mixed.Family} {f : ℕ → Mixed.Family}

theorem extract_box (h : TransitiveZF M) (hc : InternalChoice M)
    (ip : IsUF M p) (hv : IsUF M v) (hf : Seq M f) (he : Limits M p v f)
    (hm : ∀ i, Increasing M (f i))
    (hn : ∀ i, ∀ D ∈ v, ∀ w ∈ reals M, patchTest M D w (f i) ≠ v)
    (Q : Box M v) (hQ : {i | ∀ R : Box M v, R.Inside Q →
      ∃ x ∈ reals M, ∃ y ∈ reals M, R.Has x y ∧
        (x ∆ y ∈ f i ↔ ¬ (x ∈ f i ↔ y ∈ f i))} ∈ p) :
    ∃ g, Seq M g ∧ (∀ i, IsUF M (g i)) ∧ Limits M p v g ∧
      {i | g i ≠ v ∧ ∀ x ∈ reals M, Local M v (patchTest M Q.D Q.x (f i)) x →
        (x ∈ patchTest M Q.D Q.x (f i) ↔ x ∈ g i)} ∈ p := by
  let a (i : ℕ) := patchTest M Q.D Q.x (f i)
  have md := hv.subset Q.large
  have sa : Seq M a := hf.patch h md Q.hx
  have ra (i : ℕ) : Regular M v (a i) := regular_fill h hv (hm i) (hn i) Q.large Q.hx
  have la : Limits M p v a := by
    have eq : patchTest M Q.D Q.x v = v := by
      ext x
      exact ⟨fun e => (patch_mem_iff h hv Q.large Q.hx e.1).mp e.2,
        fun e => ⟨hv.subset e,(patch_mem_iff h hv Q.large Q.hx (hv.subset e)).mpr e⟩⟩
    rw [← eq]
    exact he.patch h md Q.hx
  have mu := univ_real h
  obtain ⟨z,mz,hz⟩ := both_local h hc hv sa ra mu
  have hh := ip.inter hQ ((la.variation h ip hv sa mu mz).mp hv.univ)
  obtain ⟨g,sg,ug,eg⟩ := choose_extensions h (hc.dependentChoice h) hv sa (ip.subset hh) (by
    intro i hi
    apply boxed_ultrafilter h hv Q (hf.internal h i) (hm i) (hn i) hi.1
      mz (symm_real h mz mu) (hz i).1 (hz i).2
    have hd := mem_symmDiff.mp hi.2
    exact fun e => hd.elim (fun d => d.2 (e.mp d.1)) (fun d => d.2 (e.mpr d.1)))
  have large := eg.symm ▸ hh
  exact ⟨g,sg,ug,la.local_extension h hc ip hv sa ra sg ug large (fun _ e => e.2),large⟩

end Idempotent_Ultrafilters.Universe.Rel
