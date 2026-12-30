module

public import Idempotent_Ultrafilters.FefermanReals

/-!
# Fresh pieces of one extra row

At time n a finite computation has only used the prescribed base rows
and the first n pieces of a spare row. Its next real label can be moved
into the enlarged region while preserving a prescribed condition.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse

abbrev Labels := ℕ → Set (Set ℕ)
abbrev Agreement := ℕ → Set (P rows) → Prop

def Fresh {M : Set V} (h : TransitiveZF M) (G : Set (P rows)) (c : V)
    (R : Labels) (E : Agreement) : Prop :=
  ∀ n, ∀ a, ∀ fa : FiniteV a, ∀ sa : a ⊆ rows, ∀ p ∈ G,
    ∃ J, View h G J ∧ p ∈ J ∧ trace c J = trace c G ∧ E n J ∧
      reals (stage h J fa sa) ⊆ R (n+1)

def StableLabels {M : Set V} (h : TransitiveZF M) (G : Set (P rows)) (c : V)
    (R : Labels) (E : Agreement) : Prop :=
  ∀ n, ∀ X ∈ R n, ∃ u ∈ M, (cohen h).value G u = real X ∧
    ∀ J, View h G J → trace c J = trace c G → E n J → (cohen h).value J u = real X

structure OrderedLabels (N : Set V) (R : Labels) : Prop where
  internal : omegaGraph (fun n => family (R n)) ∈ N
  reals : ∀ n, R n ⊆ Universe.reals N
  order : ∃ B ∈ N, ∃ L ∈ N, IndexOrder N B L ∧ ∀ n, family (R n) ⊆ B

def Bands {M : Set V} (h : TransitiveZF M) (G : Set (P rows)) : Prop :=
  ∀ c, block c → ∃ (R : Labels) (E : Agreement), (∀ n J, E (n+1) J → E n J) ∧
    StableLabels h G c R E ∧ OrderedLabels (model h G) R ∧ Fresh h G c R E

end Idempotent_Ultrafilters.Universe.Feferman
