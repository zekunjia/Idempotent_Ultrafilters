module

public import Idempotent_Ultrafilters.MassCircuitDecoded

/-! # A common marginal for all masks and subreservoirs of a ground listing -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law Law.Orbit

namespace Encoding

variable (E : Encoding) (c : Word ↪ ℕ) (C : Listing)
  (small : ∀ i, E.raw c (C.term i) ∈ N)
  (outer : omegaGraph (fun i => E.raw c (C.term i)) ∈ W)

include small outer in
noncomputable def present : Presentation N W c C where
  program i := E.program c (C.term i) (small i)
  available := outer
  repeats i j h := E.subtree c _ (by rw [h])
  truth := E.reads C
  empty := E.decode_zero c C
  atom := E.decode_atom c C
  nor := E.decode_nor c C
  oracle := E.decode_oracle c C
  test := E.decode_test c C

set_option synthInstance.maxSize 512

include small outer in
/-- Any enumeration of individually ground-coded terms with a code in
the larger universe works, including listings with repeated entries.
The embedding is shared by the mask bits and the instruction codes. -/
theorem couplings (d : System N W v R) (h : TransitiveZF W) (inc : N ⊆ W) :
    ∃ ν : ProbabilityMeasure Sample, ν.map Prod.fst = Law.fair ∧
      ∀ A ∈ reals W, ∀ X ∈ reals W, X ⊆ R → X.Infinite →
        ∃ π : ProbabilityMeasure Triple, Coupling C ν.toMeasure (c ⁻¹' A) π ∧
          Meets C (c ⁻¹' A) π X := by
  let L := E.present c C small outer
  exact ⟨L.marginal d,L.fair d,fun _ ha _ hx sx xi => L.coupled d h inc ha hx sx xi⟩

end Encoding

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
