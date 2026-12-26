module

public import Idempotent_Ultrafilters.SampleSound

/-! # Soundness of an enumeration of generic rows -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M N D : Set V} {K : V} {G : Set (P K)}
    {e : InaccessibleCut M D K} {h : TransitiveZF M}
    {I : Type} [Preorder I] {S : Site N I} {J : Mixed.Family}

/-- The sign of a mask is valid on any infinite set whose tail agrees
with the indicated answer in every row of a complete label listing. -/
theorem Intermediate.sound_menu (m : Intermediate e h G N)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {C : V} (mc : C ∈ D) (small : S.carrier ⊆ C)
    (hj : EndpointIdeal ((site h e.height).ext G) J)
    {x : V} (mx : x ∈ N) (φ : Formula 2)
    (he : ∀ z ∈ (site h e.height).ext G,
      z ∈ family J ↔ φ.sat ((site h e.height).ext G) (args x z))
    (t : SampleNames S) (complete : t.Complete) {z : V} (mz : z ∈ t.labels) :
    let W := (site h e.height).ext G
    ∃ L ∈ N, ∀ H, S.GroundGeneric H → S.labels H ∈ W →
      ∀ ℓ : ℕ → V, (∀ i, ℓ i ∈ t.labels) → (∀ a ∈ t.labels, ∃ i, ℓ i = a) →
      ∀ b : Bool, ((∃ p ∈ H, S.code p ∈ L) ↔ b = true) →
      ∀ Y ∈ reals W, Y.Infinite →
      (∀ j, ∃ n, ∀ m ≥ n, m ∈ Y →
        (SampleNames.Hit S H t.yes (ℓ j) ↔ m ∈ t.row H (ℓ j))) →
      SignedCylinder J (t.row H z) Y b := by
  intro W
  obtain ⟨L,ml,sign⟩ := m.sound_reading hm hc hg mc small hj mx φ he t complete mz
  refine ⟨L,ml,?_⟩
  intro H hh labels ℓ mem full b bit Y my yi tail
  obtain ⟨F,s,read,agree⟩ := t.reading H ℓ mem full
  apply sign H hh labels F s read b bit Y my
  refine ⟨yi,fun j => ?_⟩
  obtain ⟨n,hn⟩ := tail j
  exact ⟨n,fun k hk e => (agree j k).mp (hn k e hk)⟩

end Idempotent_Ultrafilters.Universe.Collapse
