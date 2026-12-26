module

public import Idempotent_Ultrafilters.LambdaCoreDetect
public import Idempotent_Ultrafilters.LambdaCoreFree
public import Idempotent_Ultrafilters.LambdaRecursiveProof
public import Idempotent_Ultrafilters.SatNegative

/-! # Search and failure of compositional truth without indexed arithmetic laws -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace CoreSearch

open Search Term

variable {H : List (Form Γ)} {u : Var Γ F} {v : Var Γ R}

open Henkin

noncomputable def statement : Form [] :=
  .all F (.imp (freeness .zero) (.ex F (searches .zero)))

theorem statement_unindexed : statement.Unindexed := by
  refine ⟨freeness_unindexed _,?_⟩
  simp only [searches,hasZero,isZero,Form.Unindexed,Term.Unindexed,true_and]

/-- Quantifier-free induction and quantifier-free choice, using just
the recursor, abstraction, combinators and successor. -/
theorem free_implies_search : Bare [] statement := by
  apply Proof.gen
  apply Proof.intro
  have d : Bare [freeness (Γ := [F]) .zero] (requirements .zero) := .left first
  exact .mp (.intro (search .zero (List.mem_cons_self ..))) d

theorem meaning : statement.holds () ↔ searchSentence.holds () :=
  forall_congr' fun u : F.den => imp_congr (freeness_iff u) Iff.rfl

noncomputable def underFree (p : Form []) : Form [] :=
  .all F (.imp (freeness .zero) p.wk)

theorem underFree_iff (p : Form []) : (underFree p).holds () ↔ p.holds () :=
  (show (underFree p).holds () ↔ (consequence p).holds () from
    forall_congr' fun u : F.den => imp_congr (freeness_iff u) Iff.rfl).trans (consequence_iff p)

theorem no_sufficient {p : Form []} {full : Bool}
    (d : Proof full [] (.imp p (truthSets.expand defaultExpansion)) .recursion) :
    ¬ Proof full [] (underFree p) .recursion := by
  intro e
  exact satisfaction_false ((truthSets.holds_expand defaultExpansion ()).mp (sound d
    ((underFree_iff p).mp (sound e))))

theorem no_satisfaction (full : Bool) :
    ¬ Proof full [] (underFree (truthSets.expand defaultExpansion)) .recursion :=
  no_sufficient (.intro first)

theorem negative_unindexed : (underFree (truthSets.expand defaultExpansion)).Unindexed := by
  refine ⟨freeness_unindexed _,?_⟩
  rw [← Form.expand_wk]
  exact Form.expand_unindexed defaultExpansion _

end CoreSearch

end Idempotent_Ultrafilters.Higher.Lambda
