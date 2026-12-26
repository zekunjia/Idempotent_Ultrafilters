module

public import Idempotent_Ultrafilters.RelCoreLocal

/-! # Finite constraints on a coded filter and its visible readings -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M N : Set V}

namespace Sample

/-- All relations are on positions in enumerations, not on conditions
themselves. The matrix uses separate row and test-point indices. -/
structure Diagram where
  le : ℕ → ℕ → Prop
  compatible : ℕ → ℕ → Prop
  request : ℕ → ℕ → Prop
  mask : Bool → ℕ → ℕ → Prop
  row : Bool → ℕ → ℕ → ℕ → Prop
  sign : Bool → ℕ → Prop

namespace Diagram

variable (d : Diagram)

def Edge (U : Set ℕ) (i j : ℕ) :=
  i ∈ U → (d.le i j → j ∈ U) ∧ (j ∈ U → d.compatible i j)

def Reports (b : Bool) (A R U : Set ℕ) (i j m : ℕ) :=
  i ∈ U → (d.sign (!b) i → False) ∧
    (d.mask true i j → j ∈ A) ∧ (d.mask false i j → j ∉ A) ∧
    (d.row true i j m → Bases.cell j m ∈ R) ∧
    (d.row false i j m → Bases.cell j m ∉ R)

def Check (b : Bool) (n k : ℕ) (A R U : Set ℕ) :=
  (∃ i < k, i ∈ U ∧ d.request n i) ∧
    ∀ i < n, ∀ j < n, d.Edge U i j ∧ ∀ m < n, d.Reports b A R U i j m

def Pass (b : Bool) (A R U : Set ℕ) :=
  (∀ n, ∃ i ∈ U, d.request n i) ∧
    (∀ i j, d.Edge U i j) ∧ ∀ i j m, d.Reports b A R U i j m

end Diagram

end Sample

end Idempotent_Ultrafilters.Universe
