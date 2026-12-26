module

public import Idempotent_Ultrafilters.SecondTruthLemma
public import Idempotent_Ultrafilters.SecondSound
public import Idempotent_Ultrafilters.SecondSentences
public import Idempotent_Ultrafilters.SecondEquivalence

/-! # Completeness and a finite proof of the equivalence from numerical tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open Lambda.Henkin

namespace Ground

variable {H : List Form} {p : Form}

/-- If a sentence is true in every two-sorted model of the schemes and
hypotheses then a finite list of ground instances propositionally implies it. -/
theorem complete (k : ∀ S : System, S.Base → (∀ q ∈ H, q.holds S [] []) →
    p.holds S [] []) : Proof H p := by
  apply compact
  intro d h
  have b : h.system.Base := h.system.base_iff.mpr fun a v w => h.schemes a v w
  refine (h.realization [] [] p).mp (k h.system b ?_)
  exact fun q m => (h.realization [] [] q).mpr (h (.input m))

theorem semantic_iff : Proof H p ↔
    ∀ S : System, S.Base → (∀ q ∈ H, q.holds S [] []) → p.holds S [] [] :=
  ⟨Proof.sound,complete⟩

end Ground

noncomputable def tests : List Form := System.tests.map test

theorem tests_iff (S : System) :
    (∀ q ∈ tests, q.holds S [] []) ↔ ∀ p ∈ System.tests, FiniteTest.Valid S.carrier p := by
  simp only [tests,List.forall_mem_map,holds_test]

theorem truth_iff_omega : Ground.Proof tests (truth.iff omega) := by
  apply Ground.complete
  intro S b h
  rw [Form.holds_iff,holds_truth,holds_omega]
  exact System.truth_iff_oj b ((tests_iff S).mp h)

end Idempotent_Ultrafilters.Higher.Second
