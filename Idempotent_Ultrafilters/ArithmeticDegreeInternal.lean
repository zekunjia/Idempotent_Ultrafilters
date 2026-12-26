module

public import Idempotent_Ultrafilters.ArithmeticDegreeRealize
public import Idempotent_Ultrafilters.FcElementaryQueries
public import Idempotent_Ultrafilters.FcElementaryTrees

/-! # Open-code schemes for internal satisfaction and internal heights -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace BaireScheme

open Chain
open Lambda.Henkin (Frame)

open Lambda.Henkin.Tables

def queries : Form [N,R,R] :=
  (isCode (.var .here)).and (satisfied (.var (.there (.there .here)))
    (.var (.there .here)) (.var .here))

def trees : Form [N,R,R] :=
  VarTree.bounded (.var .here) (.var (.there (.there .here))) (.var (.there .here))

variable {C : Chain .elementary} (v : C.Framed false)
  [v.model.SyntaxLaws] (t : v.model.SatAll)

include v t

theorem tree_realize [Frame.VarTree.Laws v.model] (e : Assignment C.tower [R]) :
    C.Holds e (statement trees) := by
  refine realize v e ?_ (t.disjoint_trees (embed C (e .here)))
  intro i x
  exact VarTree.holds_bounded_in v _ _ _

theorem query_realize [v.model.DomainLaws] (e : Assignment C.tower [R]) :
    C.Holds e (statement queries) := by
  have valid : Frame.Numeric v.model [Lambda.N] (fun a => v.model.Valid a.2) :=
    Frame.Numeric.eq (Frame.Poly.last.left.binary Internal.SatLang.clip_pr Frame.Poly.last.right)
      Frame.Poly.last.right
  have ap := Frame.Approx.fixed (P := v.model.Valid) valid
  have u : v.model.Projects := ⟨v.model.project_of_sat t⟩
  refine realize v e ?_ ((ap.conj (t.disjoint_queries (embed C (e .here))).approx).baire u)
  intro i x
  rw [queries,holds_and,v.holds_isCode]
  apply and_congr_right
  intro hi
  exact v.holds_satisfied _ _ _ hi

omit v t in
theorem query_tests :
    BasicProof [fcBase,fcSyntax,fcDomain,truthSets] (.all R (statement queries)) := by
  apply complete_finite
  intro C f _ prem
  have dom := (holds_fcDomain C).mp (prem fcDomain (by simp))
  let _ : f.model.DomainLaws := ⟨fun _ => dom⟩
  exact holds_all.mpr fun _ => query_realize f (f.holds_truthSets.mp (prem _ (by simp))) _

omit v t in
theorem tree_tests :
    BasicProof [fcBase,fcSyntax,fcTree,truthSets] (.all R (statement trees)) := by
  apply complete_finite
  intro C f _ prem
  have tr := (holds_fcTree C).mp (prem fcTree (by simp))
  let _ : Frame.VarTree.Laws f.model := ⟨fun _ => tr⟩
  exact holds_all.mpr fun _ => tree_realize f (f.holds_truthSets.mp (prem _ (by simp))) _

end BaireScheme

end Idempotent_Ultrafilters.Higher.Fc.Henkin
