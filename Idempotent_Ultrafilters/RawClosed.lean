module

public import Idempotent_Ultrafilters.RawGeneric
public import Idempotent_Ultrafilters.UniverseFusion

/-! # Countable closure relative to the ground universe -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

/-- Lower bounds are required only for decreasing sequences whose
entire coded graph belongs to the ground model. -/
def Closed : Prop :=
  ∀ s : ℕ → P, omegaGraph (fun i => S.code (s i)) ∈ M →
    (∀ i, s (i+1) ≤ s i) → ∃ p, ∀ i, p ≤ s i

end Idempotent_Ultrafilters.Universe.Site
