module

public import Idempotent_Ultrafilters.RawClosed

/-! # Coded active states and serial transitions below a condition -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

def ActiveAt (E p x : V) := ZFSet.pair p x ∈ E

def EdgeAt (R p x y : V) := ZFSet.pair p (ZFSet.pair x y) ∈ R

def serial_below (B E R : V) (p : P) :=
  ∀ q ≤ p, ∀ x ∈ B, ActiveAt E (S.code q) x →
    ∃ r ≤ q, ∃ y ∈ B, ActiveAt E (S.code r) y ∧ EdgeAt R (S.code r) x y

end Idempotent_Ultrafilters.Universe.Site
