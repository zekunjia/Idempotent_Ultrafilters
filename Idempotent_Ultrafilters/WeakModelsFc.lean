module

public import Idempotent_Ultrafilters.WeakGraphCore
public import Idempotent_Ultrafilters.FcProgramTests
public import Idempotent_Ultrafilters.ProgramDomainInduction
public import Idempotent_Ultrafilters.ArithmeticDegreeInternal

/-! # Weak arithmetic frames in the elementary combinator calculus

A program with numerical parameters is represented by a binary program
applied to a single packed parameter. The remaining dummy argument of
the combinator name is dealt with by pointwise distribution.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Programs

open Ty Henkin
open PRCode (Vocabulary)
open Lambda.Henkin (Frame)

variable {C : Chain .elementary} {V : Vocabulary}

theorem Valid.captured (d : Valid V (ops C)) {f : C.Num → C.Num}
    (h : d.model.Computed f) : C.carrier.Realizes f := by
  obtain ⟨x,p,hp⟩ := h.program d.arithmetic
  let b := apply C 0 (low 2) (C.val C.emptyAssignment (name p)) x
  refine ⟨C.dist (k := 0) b (C.constant (r := 0) C.zero),fun i => ?_⟩
  refine (C.dist_app (k := 0) b _ i).trans ?_
  exact (congrArg (apply C 0 N (apply C 0 R b i))
    (C.constant_app (r := 0) C.zero i)).trans (hp i)

noncomputable def Valid.weak (d : Valid V (ops C)) (k : V.Core) (v : C.Framed false)
    (a : v.model.Projects) : Frame.Weak v.model :=
  ⟨V,d.model,d.implements,k,d.arithmetic,d.captured,a⟩

/-- Eliminate the frame hypotheses, leaving only a finite collection of
program equations and the object-language truth-set principle. -/
theorem prove_weak (k : V.TreeOps) (l : V.DomainOps) {p : Form []}
    (a : ∀ (C : Chain .elementary) (v : C.Framed false)
      [v.model.SyntaxLaws] [Frame.VarTree.Laws v.model] [v.model.DomainLaws],
      Frame.Weak v.model → v.model.SatAll → C.Holds C.emptyAssignment p) :
    Proves V (.imp truthSets p) := by
  apply prove
  intro C d
  apply Chain.holds_imp.mpr
  intro t
  have b := d.implements.base_tests k.toWordOps d.arithmetic
  let v := Chain.basicLaws b
  let _ : v.model.SyntaxLaws := Chain.basicSyntax b
    (d.implements.syntax_tests k.toSyntaxOps d.arithmetic)
  let _ : Frame.VarTree.Laws v.model := ⟨fun _ => d.implements.tree_tests k d.arithmetic⟩
  let _ : v.model.DomainLaws := ⟨fun _ => d.implements.domain_tests l d.arithmetic⟩
  have h := v.holds_truthSets.mp t
  exact a C v (d.weak k.toCore v ⟨v.model.project_of_sat h⟩) h

end Idempotent_Ultrafilters.Higher.Fc.Programs
