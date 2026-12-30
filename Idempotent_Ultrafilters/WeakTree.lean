module

public import Idempotent_Ultrafilters.WeakTreeQuery

/-! # One uniform numerical program for all variable-height evaluations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

open Internal Scope

variable {C : Frame false} (d : Weak C)

theorem tree_compiles [C.SyntaxLaws] [C.DomainLaws] [VarTree.Laws C]
    (v : d.V.QueryOps) (h : C.SatAll) :
    ∃ u : PRCode 1,
      (∀ i, C.Valid (d.M.unary u i)) ∧
      ∀ c : C.Real, ∃ B, C.Bits B ∧
        (∀ z, C.read B z = C.zero ↔ C.read c (C.left z) = C.right z) ∧
        ∀ (i : C.Num) (X : C.Real), C.Bits X →
          ((∃ V, VarTree.AtHeight i c X V ∧ C.read V C.zero = C.zero) ↔
            asserts B (d.M.unary u i) X) := by
  let _ := d.symbols v
  let _ : C.Odd := ⟨fun _ => d.implements.odd_test v d.arith⟩
  obtain ⟨p,hp⟩ := node (C := C)
  obtain ⟨q,hq⟩ := leaf (C := C)
  have hu : C.Projects := ⟨C.project_of_sat h⟩
  refine ⟨d.query p q,d.query_valid p q,fun c => ?_⟩
  obtain ⟨B,b,g⟩ := graph_real C c
  refine ⟨B,b,g,fun i X x => ?_⟩
  let a : Data C := ⟨c,B,X,g,x⟩
  rw [VarTree.root_iff hu h.iterations]
  have test (t : C.Real)
      (r : (VarTree.op c).Rows (fun z => VarTree.leaves c z X) (C.column t)) :
      asserts B (d.M.unary (d.query p q) i) X ↔ C.column t i C.zero := by
    apply d.query_iff h B X p q (Y := C.column t)
      (Numeric.column t Poly.last.wk Poly.last)
    · exact fun z => (r.1 z).trans (hq a _ z).symm
    · exact fun j z => (r.2 j z).trans (hp a _ z).symm
  constructor
  · rintro ⟨t,r,e⟩
    exact (test t r).mpr e
  · intro e
    obtain ⟨t,r⟩ := (VarTree.op c).table hu h.iterations
      (A := fun z => VarTree.leaves c z X) (VarTree.leaves_numeric hu c X)
    exact ⟨t,r,(test t r).mp e⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
