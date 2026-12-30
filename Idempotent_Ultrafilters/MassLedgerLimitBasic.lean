module

public import Idempotent_Ultrafilters.MassLedgerData

/-! # Joint observations indexed by a ground shift -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words
open scoped Classical

variable {N : Set V} {B : V}

/-- Extend the family to all sets; the tracing filter concentrates on actual masks. -/
noncomputable def pick (h : TransitiveZF N) (g : V) : Member (masks N) :=
  if e : g ∈ masks N then ⟨g,e⟩ else origin h

noncomputable def translated (h : TransitiveZF N) (q : Syntax N B)
    (μ : ProbabilityMeasure (Signals N B)) (c : Word ≃ ℕ) (s : ℕ → Member B) (g : V) :=
  (μ.map q.board).map (pairScan c.toEmbedding s (origin h) (pick h g))

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
