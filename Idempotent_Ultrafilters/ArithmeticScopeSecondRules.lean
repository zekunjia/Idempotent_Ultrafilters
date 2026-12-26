module

public import Idempotent_Ultrafilters.ArithmeticScopeSecondProof
public import Idempotent_Ultrafilters.SecondRecursion

/-! # One fixed finite collection of recursion equations for the entire iteration scheme -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open PRCode.Vocabulary

private theorem conjunction (S : System) (T : List Form) :
    (T.foldr Form.both (.eq .zero .zero)).holds S [] [] ↔
      ∀ q ∈ T, q.holds S [] [] := by
  induction T with
  | nil => simp [Form.holds]
  | cons _ _ ih => simp only [List.foldr_cons,Form.holds,ih,List.forall_mem_cons]

theorem finite_recursion_tests :
    ∃ H : List Form, (∀ q ∈ H, Programs.Scheme machines q) ∧
      ∀ S : System, S.Base → (∀ q ∈ H, q.holds S [] []) → ∀ p ∈ tests, p.holds S [] [] := by
  have k : ∃ H : List Form, (∀ q ∈ H, Programs.Scheme machines q) ∧
      Ground.Proof H (tests.foldr Form.both (.eq .zero .zero)) := by
    apply Ground.finite_inputs
    intro S s a
    have d : Fc.Programs.Valid machines (Programs.ops machines S) := Programs.valid_of_holds a
    exact (conjunction S tests).mpr ((tests_iff S).mpr
      (machines_all (Programs.implements d) (Programs.arithmetic d s)))
  obtain ⟨H,e,d⟩ := k
  exact ⟨H,e,fun S s a => (conjunction S tests).mp (d.sound S s a)⟩

theorem recursion_iteration :
    ∃ H : List Form, (∀ q ∈ H, Programs.Scheme machines q) ∧
      (∀ q ∈ H, ∀ D : Set (Set ℕ), q.holds (System.onNaturals D) [] []) ∧
      ∀ p : Form, Step 1 p → Ground.Proof H (truth.imp (iterate p)) := by
  obtain ⟨H,e,d⟩ := finite_recursion_tests
  exact ⟨H,e,fun q m => Programs.Scheme.sound (e q m),
    fun _ a => Ground.complete fun S s t => (iteration a).sound S s (d S s t)⟩

end Idempotent_Ultrafilters.Higher.Second
