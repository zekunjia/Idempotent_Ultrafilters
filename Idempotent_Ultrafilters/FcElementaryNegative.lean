module

public import Idempotent_Ultrafilters.FcCoreSearch
public import Idempotent_Ultrafilters.FcSatNegative
public import Idempotent_Ultrafilters.FcFullTree

/-! # Counterexamples with the elementary formulation of freeness -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace SmallSearch

open Ty Term Search

variable {H : List (Form Γ)} {u : Var Γ F} {v : Var Γ R}

variable {rules : ArithmeticRules} {full : Bool}

def separate (p : Form [R]) : Form [] :=
  .all F (.imp (freeness .here) (Dis (.var .here)
    (p.subst (lift (Γ := []) (Δ := [F]) (fun v => nomatch v)))))

theorem no_arithmetic (full : Bool) (rules : ArithmeticRules) :
    ∃ p : Form [R], Elementary p ∧ ¬ Proof full [] (separate p) rules := by
  obtain ⟨p,hp,h⟩ := arithmetic_counterexample
  refine ⟨p,hp,fun d => h ?_⟩
  intro u e
  exact sound d.widen u ((freeness_iff u).mpr e)

def separateTree (k : ℕ) : Form [] :=
  let u : Term [R,F] F := .var (.there .here)
  let p : Form [R,R,F] := Henkin.VarTree.evalAt k (.var (.there .here)) (.var .here) (.num 0)
  .all F (.imp (freeness .here) (.all R (Henkin.disagreement u p)))

theorem no_tree (full : Bool) (rules : ArithmeticRules) :
    ∃ k, ¬ Proof full [] (separateTree k) rules := by
  obtain ⟨k,h⟩ := Henkin.tree_counterexample
  refine ⟨k,fun d => h ?_⟩
  intro u c e
  exact sound d.widen u ((freeness_iff u).mpr e) c

def underFree (p : Form []) : Form [] := .all F (.imp (freeness .here) p.wk)

theorem no_sufficient {p : Form []} (d : Proof full [] (.imp p truthSets) rules) :
    ¬ Proof full [] (underFree p) rules := by
  intro g
  have hf := (free_iff (.var .here) (push (t := F) recursiveUF emptyEnv)).mpr recursiveUF_free
  have hp := (p.holds_wk (u := F) recursiveUF emptyEnv).mp
    (sound g.widen recursiveUF ((freeness_iff _).mpr hf))
  exact satisfaction_false (sound d.widen hp)

theorem no_satisfaction (full : Bool) (rules : ArithmeticRules) :
    ¬ Proof full [] (underFree truthSets) rules :=
  no_sufficient (.intro (.hyp (List.mem_cons_self ..)))

end SmallSearch

end Idempotent_Ultrafilters.Higher.Fc
