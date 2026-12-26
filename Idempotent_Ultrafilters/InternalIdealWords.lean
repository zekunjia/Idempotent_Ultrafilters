module

public import Idempotent_Ultrafilters.InternalIdealArrays

/-! # Reading the internal rule directly as a rule on finite words -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Arrays

open ForcingName Set Binary Words

variable {M : Set V} {J : Mixed.Family}

def wordIdeal (J : Mixed.Family) : Set Mask := {A | numbers A ∈ J}

theorem accept_iff_holds (h : TransitiveZF M) (hj : EndpointIdeal M J) (Y : Set ℕ) (A : Mask) :
    Accept J Y (numbers A) ↔ Holds (wordIdeal J) Y A := by
  have mx' : mask (high ⁻¹' Y) = mx Y := by
    ext s
    change high (encode s) ∈ Y ↔ hi s ∈ Y
    rw [high_encode]
  let E := (high ⁻¹' Y) \ numbers A
  have err : numbers (mx Y \ A) = E \ {0} := by
    have eq : mask E = mx Y \ A := by
      change mask (high ⁻¹' Y) \ mask (numbers A) = _
      rw [mx',mask_numbers]
    rw [← eq,numbers_eq]
  have m0 := Two.finite_real h (finite_singleton 0)
  have small : ({0} : Set ℕ) ∈ J := by
    apply hj.downward _ m0 _ ((hj.finite _ m0).mpr (finite_singleton 0))
    rintro _ rfl
    exact show high 0 = 0 by simp [high]
  change E ∈ J ↔ numbers (mx Y \ A) ∈ J
  rw [err]
  refine ⟨fun e => hj.downward _ (diff_real h (hj.subset e) m0) _ e sdiff_subset,fun e => ?_⟩
  by_cases mz : 0 ∈ E
  · have eq : E \ {0} ∪ {0} = E := by
      ext i
      by_cases i0 : i = 0 <;> simp [i0,mz]
    rw [← eq]
    exact hj.union _ e _ small
  have eq : E \ {0} = E := by
    ext i
    by_cases i0 : i = 0 <;> simp [i0,mz]
  rwa [eq] at e

/-- All and only internally coded solutions of Boolean section algebras
that pass both error tests for every entry belong to the rule. -/
theorem rule_iff (h : TransitiveZF M) (hj : EndpointIdeal M J)
    (I : Instance) (S : Solution I) :
    rule M J I S ↔ record S ∈ M ∧ BooleanRange I ∧ S.Sound (wordIdeal J) := by
  simp only [rule,Sound,Solution.Sound,accept_iff_holds h hj]

end Idempotent_Ultrafilters.Universe.Arrays
