module

public import Idempotent_Ultrafilters.RelRestrict

/-! # Minimal presentation of a computed free ultrafilter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

/-- Each child is still computed, but no child represents the target on
any cell obtained by fixing the coordinates off one of its members. -/
def MinimalRows (M : Set V) (p v : Mixed.Family) :=
  ∃ f, Seq M f ∧ (∀ i, Computed M p (f i)) ∧ Limits M p v f ∧
    ∀ i, ∀ D ∈ v, ∀ w ∈ reals M, patchTest M D w (f i) ≠ v

theorem Finitary.not_free (ht : Finitary M v) (h : TransitiveZF M)
    (hv : Mixed.FreeOn (reals M) v) : False := by
  obtain ⟨k,hk⟩ := ht
  have a := Pure.tail h hv k
  apply hv.empty
  apply (hk _ (hv.subset a) _ (empty_real h) ?_).mp a
  intro i hi
  exact iff_of_false (fun e => (lt_asymm hi) e) (notMem_empty i)

theorem Computed.minimal (hg : Computed M p v) (h : TransitiveZF M)
    (hv : Mixed.FreeOn (reals M) v) : MinimalRows M p v := by
  have d (u) (hu : Computed M p u) :
      ∀ D ∈ v, ∀ w ∈ reals M, patchTest M D w u = v → MinimalRows M p v := by
    induction hu with
    | leaf _ ht _ =>
      intro D hd w hw eq
      have ht' := ht.patch h (hv.subset hd) hw
      rw [eq] at ht'
      exact (ht'.not_free h hv).elim
    | @node r f _ hf e ch ih =>
      intro D hd w hw eq
      let g := fun i => patchTest M D w (f i)
      have he : Limits M p v g := eq ▸ e.patch h (hv.subset hd) hw
      by_cases ex : ∃ i, ∃ E ∈ v, ∃ y ∈ reals M, patchTest M E y (g i) = v
      · obtain ⟨i,E,ee,y,hy,ey⟩ := ex
        apply ih i _ (hv.inter ee hd) _ (fill_mem h (hv.subset hd) hw hy)
        rw [patch_nested h (hv.subset ee) hy]
        exact ey
      · exact ⟨g,hf.patch h (hv.subset hd) hw,fun i => (ch i).patch h (hv.subset hd) hw,
          he,fun i E ee y hy ey => ex ⟨i,E,ee,y,hy,ey⟩⟩
  apply d _ hg _ hv.univ _ (empty_real h)
  ext x
  have e : Selective.fill univ ∅ x = x := by simp [Selective.fill]
  exact ⟨fun a => e ▸ a.2,fun hx => ⟨hv.subset hx,e.symm ▸ hx⟩⟩

end Idempotent_Ultrafilters.Universe.Rel
