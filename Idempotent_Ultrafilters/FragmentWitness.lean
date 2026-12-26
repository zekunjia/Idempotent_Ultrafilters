module

public import Idempotent_Ultrafilters.FragmentZfWitness

/-! # A single membership sentence for mixed avoidance -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName

variable {M : Set V}

theorem qualifies_iff (h : TransitiveZF M) (dc : DependentChoice M) {w : V} (mw : w ∈ M) :
    Qualifies M w ↔ ∃ W, family W = w ∧ Mixed.FreeOn (reals M) W ∧
      Mixed.AvoidsOn (reals M) W := by
  let _ := dc
  exact qualifies_iff_zf h mw

theorem witness_sentence :
    ∃ φ : Formula 0, ∀ M, TransitiveZF M → DependentChoice M →
      (HasWitness M ↔ φ.sat M Fin.elim0) := by
  obtain ⟨φ,e⟩ := witness_sentence_zf
  exact ⟨φ,fun M h _ => e M h⟩

end Idempotent_Ultrafilters.Universe.Fragment
