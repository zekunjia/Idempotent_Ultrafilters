module

public import Idempotent_Ultrafilters.SampleGenericAntichain
public import Idempotent_Ultrafilters.InternalGeneric

/-! # Generic filters from compatible menu choices -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {B W : Set V} {I : Type} [Preorder I] (S : Site B I) {p : ℕ → I}

/-- The selected conditions need not be a descending chain. Compatibility
and meeting each ground dense set suffice for the upward closure. -/
theorem generic_choices (h : TransitiveZF B) (ok : ∀ i j, Together (p i) (p j))
    (hit : ∀ t ∈ B, Dense {q | S.code q ∈ t} → ∃ i, S.code (p i) ∈ t) :
    S.GroundGeneric {q | ∃ i, p i ≤ q} := by
  apply S.generic_of_hits h
  · rintro _ _ ⟨i,hi⟩ le
    exact ⟨i,hi.trans le⟩
  · rintro _ _ ⟨i,hi⟩ ⟨j,hj⟩
    obtain ⟨r,ri,rj⟩ := ok i j
    exact ⟨r,ri.trans hi,rj.trans hj⟩
  · intro t ht hd
    obtain ⟨i,hi⟩ := hit t ht hd
    exact ⟨p i,⟨i,le_rfl⟩,hi⟩

/-- The ground comparison graph suffices to read the generated labels in
any larger transitive model containing the coded sequence of choices. -/
theorem labels_choices (h : TransitiveZF B) (hw : TransitiveZF W) (sub : B ⊆ W)
    (hp : omegaGraph (fun i => S.code (p i)) ∈ W) :
    S.labels {q | ∃ i, p i ≤ q} ∈ W :=
  (S.rebase h hw sub).labels_chain hw (s := p) hp

end Idempotent_Ultrafilters.Universe.Site
