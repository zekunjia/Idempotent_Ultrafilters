module

public import Idempotent_Ultrafilters.FcElementaryFinite
public import Idempotent_Ultrafilters.FcCodedQueries
public import Idempotent_Ultrafilters.NumericalTableDomain

/-!
# Local disagreement for coded satisfaction queries

Only a queried oracle is tested for a satisfaction table. The four
arithmetic hypotheses do not assert existence of satisfaction tables.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

open Lambda.Henkin (Frame FiniteTest)
open Lambda.Henkin.Tables

theorem coded_queries_from_finite_tests :
    BasicProof [fcBase, fcSyntax, fcDomain, FiniteTest.fc Frame.oddTest] codedQueries := by
  apply complete_finite
  intro C f _ prem
  have dom := (holds_fcDomain C).mp (prem fcDomain (by simp))
  have odd := (FiniteTest.holds_fc C Frame.oddTest).mp (prem _ (by simp))
  let _ : f.model.DomainLaws := ⟨fun _ => dom⟩
  let _ : f.model.Odd := ⟨fun _ => odd⟩
  exact f.queries

end Idempotent_Ultrafilters.Higher.Fc.Henkin
