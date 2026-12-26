module

public import Idempotent_Ultrafilters.MassJoinTruth
public import Idempotent_Ultrafilters.MassRows

/-! # Indexed names for event-valued rows and their answer bits -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName Set

variable {M : Set V} {d : Space M} {A B U s t : V}

/-- One system of labels for sequences of events. The answers need
not be a function of the row alone. All equalities used for coverage
are modulo mutual refinement. -/
structure Atlas (d : Space M) where
  labels : V
  inside : labels ∈ M
  row : V → ℕ → V
  yes : V → V
  row_term : ∀ {k} {a : Env k → V} {i : Env k → ℕ}, Term M a → Number M i →
    Term M fun v => row (a v) (i v)
  yes_term : Endomap M yes
  event : ∀ a ∈ labels, d.Event (yes a) ∧ ∀ i, d.Event (row a i)
  complete : ∀ f, omegaGraph f ∈ M → (∀ i, d.Event (f i)) →
    ∃ a ∈ labels, ∀ i, Below d.w (row a i) (f i) ∧ Below d.w (f i) (row a i)

namespace Atlas

variable (L : d.Atlas)

def Correct (H : Set d.P) (a : V) (m : ℕ) :=
  d.Hit H (L.yes a) ↔ d.Hit H (L.row a m)

open scoped symmDiff in
def Paired (z : V) (w : Mixed.Family) :=
  ∀ X ∈ w, ∀ A ∈ reals M, ∃ H H' : Set d.P, d.site.GroundGeneric H ∧
    d.site.GroundGeneric H' ∧
    A = {i | d.Hit H (L.row z i)} ∆ {i | d.Hit H' (L.row z i)} ∧
      ∀ F : Finset V, (∀ a ∈ F, a ∈ L.labels) → ∀ k : ℕ, ∃ m ≥ k, m ∈ X ∧
        ∀ a ∈ F, L.Correct H a m ∧ L.Correct H' a m

end Atlas

end Idempotent_Ultrafilters.Universe.Mass.Space
