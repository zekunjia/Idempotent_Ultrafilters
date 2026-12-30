module

public import Idempotent_Ultrafilters.LawReindexStack
public import Idempotent_Ultrafilters.LawProgramTerms

/-! # Reading the stacked program with a single ground dictionary -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Program

open ForcingName

variable {N : Set V}

/-- All designated instructions are read on the same mask and lookup
function. A copied oracle gate looks up the original dictionary entry. -/
theorem stack_dict (h : TransitiveZF N) (f : ℕ → Program N) (k : ℕ → ℕ) (b : ℕ → V)
    (mf : omegaGraph (fun i => (f i).raw) ∈ N) (mk : MapCode N k) (mb : omegaGraph b ∈ N) :
    ∃ (Q : Program N) (r : V), r ∈ N ∧ opcode Q.raw 1 = 2 ∧
      (∀ i, port Q.raw 0 i = port Q.raw 1 i) ∧
      ∀ (Z : Words.Word → Bool) (y : V → Bool) (i : ℕ),
        Q.reads (Z,fun j => y (readAt r j)) (port Q.raw 0 i) ↔
          (f i).reads (Z,fun j => y (readAt (b i) j)) (k i) := by
  obtain ⟨Q,r,u,mr,op,roots,dict,ops,ports⟩ := stack_layout h f k b mf mk mb
  refine ⟨Q,r,mr,op,fun i => (roots i).1.trans (roots i).2.symm,?_⟩
  intro Z y i
  have copy (j : ℕ) :
      Q.reads (Z,fun t => y (readAt r t)) (u i j) ↔
        (f i).reads (Z,fun t => y (readAt (b i) t)) j := by
    induction j using (f i).founded.induction with
    | h j ih =>
      rw [Q.reads_eq,(f i).reads_eq,ops]
      by_cases a : opcode (f i).raw j = 0
      · simp only [ite_eq_left a]
      by_cases b₁ : opcode (f i).raw j = 1
      · simp only [ite_eq_right a,ite_eq_left b₁,ports]
      by_cases c : opcode (f i).raw j = 2
      · simp only [ite_eq_right a,ite_eq_right b₁,ite_eq_left c,ports]
        exact not_congr (exists_congr fun m => ih _ ⟨c.ge,m,rfl⟩)
      simp only [ite_eq_right a,ite_eq_right b₁,ite_eq_right c,dict]
  rw [(roots i).1]
  exact copy _

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Program
