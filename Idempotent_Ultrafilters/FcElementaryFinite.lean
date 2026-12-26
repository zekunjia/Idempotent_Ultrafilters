module

public import Idempotent_Ultrafilters.FcElementaryFrame
public import Idempotent_Ultrafilters.FcCompleteness
public import Idempotent_Ultrafilters.NumericalTableSyntax
public import Idempotent_Ultrafilters.NumericalTableSat

/-! # Interpreting the finite base tests in elementary combinator chains -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

open Lambda.Henkin.Tables

theorem complete_finite {H : List (Form [])} {p : Form []}
    (proof : ∀ C : Chain .elementary, ∀ f : C.Framed false, f.model.SyntaxLaws →
      (∀ q ∈ H, C.Holds C.emptyAssignment q) → C.Holds C.emptyAssignment p) :
    BasicProof (fcBase :: fcSyntax :: H) p := by
  apply complete
  intro C e prem
  have he : @e = @Chain.emptyAssignment .elementary C := by
    funext σ v
    exact nomatch v
  subst e
  have b := (holds_fcBase C).mp (prem fcBase (List.mem_cons_self ..))
  have s := (holds_fcSyntax C).mp (prem fcSyntax (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  exact proof C (Chain.basicLaws b) (Chain.basicSyntax b s)
    (fun q hq => prem q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))

end Idempotent_Ultrafilters.Higher.Fc.Henkin
