module

public import Idempotent_Ultrafilters.RelExtractBox
public import Idempotent_Ultrafilters.RelBoxRectangle

/-! # An internal ultrafilter presentation extracted from increasing rows -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName

variable {M : Set V} {p v : Mixed.Family} {f : ℕ → Mixed.Family}

theorem extract (h : TransitiveZF M) (hc : InternalChoice M) (hp : SelectiveOn M p)
    (wp : family p ∈ M) (hv : IsUF M v) (hf : Seq M f) (he : Limits M p v f)
    (hm : ∀ i, Increasing M (f i))
    (hn : ∀ i, ∀ D ∈ v, ∀ w ∈ reals M, patchTest M D w (f i) ≠ v) :
    ∃ B ∈ v, ∃ w ∈ reals M, ∃ g, Seq M g ∧ (∀ i, IsUF M (g i)) ∧ Limits M p v g ∧
      {i | g i ≠ v ∧ ∀ x ∈ reals M, Local M v (patchTest M B w (f i)) x →
        (x ∈ patchTest M B w (f i) ↔ x ∈ g i)} ∈ p := by
  obtain ⟨Q,hQ⟩ := rectangle h hc hp wp hv hf he
  exact ⟨Q.D,Q.large,Q.x,Q.hx,extract_box h hc (of_free wp hp.1) hv hf he hm hn Q hQ⟩

end Idempotent_Ultrafilters.Universe.Rel
