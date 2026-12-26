module

public import Idempotent_Ultrafilters.UniverseTrackLift
public import Idempotent_Ultrafilters.SampleMenuOptions
public import Idempotent_Ultrafilters.SampleMenuTable

/-! # Coded requests for predense choices -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Card

open ForcingName Set

variable {M N : Set V}

noncomputable def label (r : V) := leftPart (leftPart r)
noncomputable def pos (r : V) := num (rightPart (leftPart r))
noncomputable def name (r : V) := leftPart (leftPart (rightPart r))
noncomputable def col (r : V) := num (rightPart (leftPart (rightPart r)))
noncomputable def graph (r : V) := rightPart (rightPart r)
noncomputable def option (r : V) (i : ℕ) := readAt (graph r) i

noncomputable def pack (a : V) (i : ℕ) (b : V) (m : ℕ) (g : V) :=
  ZFSet.pair (ZFSet.pair a (nat i)) (ZFSet.pair (ZFSet.pair b (nat m)) g)

def Aligned (s : ℕ → V) : Prop :=
  (∀ i, pos (s i) = i) ∧
  ∀ j m, name (s (Bases.cell j m)) = label (s j) ∧ col (s (Bases.cell j m)) = m

end Idempotent_Ultrafilters.Universe.Sample.Card
