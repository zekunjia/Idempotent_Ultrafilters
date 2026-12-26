module

public import Idempotent_Ultrafilters.UniverseAnalyticLocalTests
public import Idempotent_Ultrafilters.RelAnalyticRelation
public import Idempotent_Ultrafilters.UniverseDiagonal

/-! # Paired readings from a countable menu of choices -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample

open ForcingName
open scoped symmDiff

/-- Each option is indexed by the pair of its request and its choice number. -/
structure Menu where
  compat : ℕ → ℕ → Prop
  mask : ℕ → Prop
  bit : ℕ → Prop
  row : ℕ → Prop

namespace Menu

variable (d : Menu)

def Valid (s : ℕ → ℕ) : Prop :=
  ∀ i j, d.compat (Bases.cell i (s i)) (Bases.cell j (s j))

def maskSet (s : ℕ → ℕ) : Set ℕ :=
  {i | d.mask (Bases.cell i (s i))}

def sign (s : ℕ → ℕ) : Prop := d.bit (Bases.cell 0 (s 0))

def agree (s : ℕ → ℕ) (j m : ℕ) : Prop :=
  d.row (Bases.cell (Bases.cell j m) (s (Bases.cell j m)))

def Tail (s : ℕ → ℕ) (Y : Set ℕ) : Prop :=
  ∀ j, ∃ n : ℕ, ∀ m ≥ n, m ∈ Y → d.agree s j m

structure Indexed (W : Set V) : Prop where
  compat : Diagonal.BinaryTest W d.compat
  mask : {i | d.mask i} ∈ reals W
  bit : {i | d.bit i} ∈ reals W
  row : {i | d.row i} ∈ reals W

def Joint (W : Set V) (A Y : Set ℕ) : Prop :=
  ∃ s t : ℕ → ℕ, MapCode W s ∧ MapCode W t ∧ d.Valid s ∧ d.Valid t ∧
    A = d.maskSet s ∆ d.maskSet t ∧ d.sign s ≠ d.sign t ∧ d.Tail s Y ∧ d.Tail t Y

end Menu

end Idempotent_Ultrafilters.Universe.Sample
