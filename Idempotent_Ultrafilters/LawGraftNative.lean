module

public import Idempotent_Ultrafilters.LawGraftNativeTests

/-! # Exact inclusion of native terms in the ground layout language -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Graft

open ForcingName Set Words
open scoped Classical

variable {N : Set V} {U : ℕ → Layout N} {j : ℕ → ℕ}

set_option synthInstance.maxSize 512

namespace Native

def directory (i c : ℕ) :=
  if i = 0 then (if c = 0 then 3 else 1) else if c = 0 then 0 else i

theorem dir_mem (h : TransitiveZF N) : code directory ∈ N := by
  suffices Term N (fun _ : Env 0 => code directory) from
    this.closed Fin.elim0 (fun i => Fin.elim0 i)
  apply Term.graph_by h
  apply Term.graph_by h
  have x := ((first N 0).num h).lift
  have y := (first N 1).num h
  exact branch (eq_term h x 0) (branch (eq_term h y 0) (constant h 3) (constant h 1))
    (branch (eq_term h y 0) (constant h 0) x)

theorem dir_founded : WellFounded (edge (code directory)) := by
  have inactive (i : ℕ) : Acc (edge (code directory)) (i+1) := by
    refine .intro _ fun _ e => ?_
    have a := e.1
    simp [opcode,code,directory] at a
  constructor
  rintro (_|i)
  · refine .intro _ ?_
    rintro _ ⟨_,m,rfl⟩
    simpa [port,code,directory] using inactive 0
  · exact inactive i

variable (h : TransitiveZF N) (P : Program N)

noncomputable def layout : Layout N :=
  ⟨shapeTable P h,bank P h,⟨directory,dir_mem h,dir_founded,by simp [opcode,code,directory]⟩⟩

theorem live (i : ℕ) : (layout h P).live (twice i) := (even_op P i).ge

theorem target (i n : ℕ) : (layout h P).target (twice i) n =
    if P.below i n then twice n else 1 := even_port P i n

theorem test (i : ℕ) : (layout h P).test (twice i) = P.test i := by
  funext ⟨z,m⟩
  have e : port (layout h P).directory.raw (twice i + 1) 1 = twice i + 1 := by
    change port (code directory) (twice i + 1) 1 = _
    simp [port,code,directory]
  have p : (layout h P).tests.raw = code (tests P) := rfl
  rw [Layout.test,e,Bool.eq_iff_iff]
  simp only [Program.test,p,tests_metadata,decide_eq_true_eq]
  exact reads P h z _

theorem tree (i : ℕ) : (layout h P).tree (twice i) = P.tree i := by
  induction i using P.founded.transGen.induction with
  | h i ih =>
    apply term_eq
    · rw [root,P.tree_test,test]
    funext n
    rw [child _ (live h P i),P.tree_child,target]
    split
    · rename_i b
      rw [ite_eq_left (live h P n),ih _ b.1]
    · have dead : ¬(layout h P).live 1 := by
        change ¬3 ≤ opcode (code (shape P)) (twice 0 + 1)
        rw [odd_op]
        decide
      rw [ite_eq_right dead]

/-- No second, native sublanguage is needed when ranging over all
live nodes of ground layouts. -/
theorem literal_iff (h : TransitiveZF N) (t : Law.Term) :
    t ∈ System.LiteralTerms N ↔ ∃ (L : Layout N) (i : ℕ), L.live i ∧ L.tree i = t := by
  rw [System.literal_terms_iff h]
  refine ⟨?_,Or.inr⟩
  rintro (⟨P,i,_,rfl⟩|x)
  · exact ⟨layout h P,twice i,live h P i,tree h P i⟩
  · exact x

variable {W : Set V} {k : ℕ} {p : Env k → Program N}

theorem raw (w : TransitiveZF W) (t : Term W fun v => (p v).raw) :
    (Term W fun v => (layout h (p v)).shape.raw) ∧
    (Term W fun v => (layout h (p v)).tests.raw) ∧
    (Term W fun v => (layout h (p v)).directory.raw) :=
  ⟨shape_term (p := p) w t,tests_term (p := p) w t,Term.param (dir_mem w)⟩

end Native

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Graft
