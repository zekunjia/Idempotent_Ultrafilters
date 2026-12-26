module

public import Idempotent_Ultrafilters.SampleCardGood

/-! # Generic pairs over a ground family -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Card

open ForcingName Set

variable {B W : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S} {z L U r : V}

open scoped symmDiff

def correct (N : SampleNames S) (H : Set I) (a : V) (m : ℕ) :=
  SampleNames.Hit S H N.yes a ↔ m ∈ N.row H a

/-- Both filters may be external. Only ground masks and reservoirs in
the ground family are tested. -/
def Twins (N : SampleNames S) (z : V) (w : Mixed.Family) : Prop :=
  ∀ X ∈ w, ∀ A ∈ reals B, ∃ H H' : Set I,
    S.GroundGeneric H ∧ S.GroundGeneric H' ∧ A = N.row H z ∆ N.row H' z ∧
      ∀ F : Finset V, (∀ a ∈ F, a ∈ N.labels) → ∀ k : ℕ, ∃ m ≥ k, m ∈ X ∧
        ∀ a ∈ F, correct N H a m ∧ correct N H' a m

/-- Readings of a choice sequence in the indicated filter. -/
structure Reads (N : SampleNames S) (z L : V) (s : ℕ → V)
    (d : Menu) (H : Set I) (f : ℕ → ℕ) : Prop where
  mask : d.maskSet f = N.row H z
  bit : d.sign f ↔ ∃ q ∈ H, S.code q ∈ L
  row : ∀ j m, d.agree f j m ↔ correct N H (label (s j)) m

end Idempotent_Ultrafilters.Universe.Sample.Card
