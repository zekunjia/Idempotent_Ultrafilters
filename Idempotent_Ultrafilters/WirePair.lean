module

public import Idempotent_Ultrafilters.WireMachine

/-! # A selector of refinements and an encoder along a filter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Wire

variable {M N : Set V} {P : Type} [Preorder P]

structure Selector (S : Site M P) (X : V) extends Machine S X where
  same : ∀ p x, emit p x = x
  mono : ∀ p x, next p x ≤ p
  onto : ∀ p q, q ≤ p → ∃ x ∈ X, next p x = q

structure Encoder (S : Site M P) (X : V) (T : Site N P) (G : Set P) (L : Selector S X)
    extends Machine T X where
  move : ∀ p x, next p x = L.next p (emit p x)
  allowed : ∀ p ∈ G, ∀ x ∈ X, next p x ∈ G
  surj : ∀ p ∈ G, ∀ y ∈ X, L.next p y ∈ G → ∃ x ∈ X, emit p x = y
  inj : ∀ p, Function.Injective (emit p)

end Idempotent_Ultrafilters.Universe.Wire
