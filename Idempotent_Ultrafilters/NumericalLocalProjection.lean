module

public import Idempotent_Ultrafilters.SatConflict
public import Idempotent_Ultrafilters.NumericalSatProjection
public import Idempotent_Ultrafilters.NumericalMixed
public import Idempotent_Ultrafilters.NumericalBits
public import Idempotent_Ultrafilters.NumericalOpposite

/-! # Recovering numerical projection from local truth -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {C : Frame indexed} [C.SyntaxLaws] [C.Odd] {Γ Δ Θ : Ctx} {σ τ : Ty}

open Internal

/-- It is enough to have satisfaction tables for joined oracles whose
second component belongs to the filter. One of two opposite components
must belong, and negation corrects the complemented case. -/
theorem FilterTests.of_member_truth {u : C.Functional} (hu : C.FilterTests u)
    (B : C.Real) (h : ∀ X, C.Bits X → C.answer u X = C.zero → C.HasSat (C.mixed B X)) :
    C.Free u :=
  ⟨⟨C.project_of_tests (Opposes.oracles hu.opposite B h)⟩,hu.opposite⟩

theorem FilterTests.local_conflict [C.DomainLaws] {u : C.Functional} (hu : C.FilterTests u)
    (B : C.Real) (n : C.Num) :
    ∃ X : C.Real, C.Bits X ∧ ¬ (C.answer u X = C.zero ↔ asserts B n X) :=
  Opposes.conflict hu.opposite B n

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
