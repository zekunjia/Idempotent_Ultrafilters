module

public import Idempotent_Ultrafilters.LawReindexGates

/-! # Representation of events by individual ground instructions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set MeasureTheory Filter Circuit

set_option synthInstance.maxSize 512

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

/-- A gate of a well-founded ground program, modulo null sets. -/
def Express (d : System N W v R) (A : Set (Sheet d.B)) : Prop :=
  ∃ P : Program N, ∃ k, d.Meaning (readAt (P.values d) k) A

namespace Express

variable {d : System N W v R} {A B : Set (Sheet d.B)}

theorem congr (a : d.Express A) (e : A =ᵐ[d.law.toMeasure] B) : d.Express B := by
  obtain ⟨P,k,h⟩ := a
  exact ⟨P,k,h.congr e⟩

end Express

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
