module

public import Idempotent_Ultrafilters.LambdaDisjointCode
public import Idempotent_Ultrafilters.LambdaVarTreeEval
public import Idempotent_Ultrafilters.LambdaDisagreement
public import Idempotent_Ultrafilters.LambdaLimitRules

/-! # Internal two-sided codes: word predicates and hitting an open set -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace Henkin.BaireScheme

open Chain

def initial (p q : Term Γ N) : Form Γ :=
  .eq (.app (.app (.bin Word.extendsB_pr) p) q) .zero

def hits (X : Var Γ R) (t : Term Γ R) (i : Term Γ N) : Form Γ :=
  .ex N (.and (FixedTree.wordAt X.succ (.var .zero)) (lookup t.wk i.wk (.var .zero)))

variable {rules : ArithmeticRules} {C : Chain rules} {idx : Bool}
  (v : C.Framed idx) (e : Assignment C.tower Γ)

include v

theorem holds_initial (p q : Term Γ N) :
    C.Holds e (initial p q) ↔ v.model.Prefix (C.val e p) (C.val e q) := holds_eq

theorem holds_hits (X : Var Γ R) (t : Term Γ R) (i : Term Γ N) :
    C.Holds e (hits X t i) ↔ v.model.Hits (embed C (e X)) (v.model.column (C.val e t) (C.val e i)) := by
  rw [hits,holds_ex,Frame.Hits,(embed_surjective C N).exists]
  apply exists_congr
  intro p
  rw [holds_and,VarTree.holds_wordAt_in v,v.holds_lookup,val_wk,val_wk]
  rfl

end Henkin.BaireScheme

end Idempotent_Ultrafilters.Higher.Lambda
