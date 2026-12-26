module

public import Idempotent_Ultrafilters.ArithDomain
public import Idempotent_Ultrafilters.ArithTarski

/-!
# Comprehension without a simultaneous truth predicate

The arithmetic domain contains a code for each finite iterate of the
jump of any of its predicates. It contains no single code giving all the
iterates, and hence cannot supply truth sets for the prefix language.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Arith

open Internal

theorem finite_jumps {B : Truth.Rel} (hb : Coded arithmetic B) (n : ℕ) :
    Coded arithmetic (Jump.jump^[n] B) :=
  coded_iff.mpr ((coded_iff.mp hb).finite_jumps n)

theorem no_jump_table (B : Truth.Rel) : ¬ Jump.HasTruth arithmetic B := by
  rintro ⟨T,ht,hs⟩
  exact not_sat (coded_iff.mp ht) hs

theorem not_has_truth : ¬ Jump.HasTruth arithmetic (fun _ => False) :=
  no_jump_table _

theorem no_omega_code (B : Truth.Rel) : ¬ Jump.HasOmega arithmetic B :=
  fun h => no_jump_table B ((Jump.hasTruth_iff_hasOmega numerical.primitive).mpr h)

theorem not_omega : ¬ Jump.OmegaJumps arithmetic := by
  intro h
  have hb : Coded arithmetic (fun _ : ℕ => False) :=
    coded_iff.mpr ⟨.read, fun _ => Iff.rfl⟩
  exact no_omega_code _ (h _ hb)

theorem not_truth : ¬ Truth.TruthSets arithmetic :=
  fun h => not_omega ((Jump.prefix_truth_iff_omega numerical.primitive).mp h)

theorem separation :
    ∃ D : Domain, Numerical D ∧ Comprehension D ∧ ¬ Truth.TruthSets D :=
  ⟨arithmetic,numerical,comprehension,not_truth⟩

end Idempotent_Ultrafilters.Higher.Arith
