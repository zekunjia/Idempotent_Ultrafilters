module

public import Idempotent_Ultrafilters.LambdaUniformRank
public import Idempotent_Ultrafilters.LambdaJoined
public import Idempotent_Ultrafilters.LambdaTables
public import Idempotent_Ultrafilters.LambdaVarTreeEval
public import Idempotent_Ultrafilters.LambdaArRows

/-! # Closed disagreement sentences with numerical heights and codes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {C : Chain} {e : Assignment C.tower Γ}

theorem query_disagreement (ht : C.frame.Truth) {u : Term Γ F} (hu : C.Holds e (free u))
    (B : Term Γ R) (n : Term Γ N) :
    C.Holds e (disagreement u (holdsAt B.wk (.var .zero) n.wk)) := by
  have h := (Chain.free_of_holds hu).frameFree
  obtain ⟨X,b,d⟩ := (Frame.query_approx h.toProjects ht.iterations (C.val e B)).disagree h (C.val e n)
  rw [holds_disagreement]
  refine ⟨X,b,?_⟩
  rw [Chain.holds_at,Chain.val_wk,Chain.val_wk,Chain.val_var]
  change ¬ (_ ↔ Frame.queried (C := C.frame) (C.val e B) (C.val e n) (embed C (repr C X)))
  rwa [embed_repr]

theorem tree_disagreement (ht : C.frame.Truth) {u : Term Γ F} (hu : C.Holds e (free u))
    (c : Var Γ R) (n : Term Γ N) :
    C.Holds e (disagreement u (VarTree.evaluate n.wk c.succ .zero)) := by
  have h := (Chain.free_of_holds hu).frameFree
  obtain ⟨X,b,d⟩ := (Frame.root_approx h.toProjects ht.iterations (embed C (e c))).disagree h (C.val e n)
  rw [holds_disagreement]
  refine ⟨X,b,?_⟩
  rw [VarTree.holds_evaluate,Chain.val_wk]
  change ¬ (_ ↔ Frame.root (C := C.frame) (embed C (e c)) (C.val e n) (embed C (repr C X)))
  rwa [embed_repr]

def uniformSentence (p : Form [R,N,R,F]) : Form [] :=
  let u : Term [N,R,F] F := .var (.succ (.succ .zero))
  .all F (.all R (.all N (.imp (free u) (disagreement u p))))

def treeUniform : Form [] :=
  uniformSentence (VarTree.evaluate (.var (.succ .zero)) (.succ (.succ .zero)) .zero)

def queryUniform : Form [] :=
  uniformSentence (holdsAt (.var (.succ (.succ .zero))) (.var .zero) (.var (.succ .zero)))

theorem variable_trees : Proves [truth] treeUniform := by
  apply complete
  intro D a prem
  have ht := Chain.holds_truth.mp (prem truth (by simp))
  simp only [treeUniform,uniformSentence,Chain.holds_all,Chain.holds_imp]
  intro u c n h
  exact tree_disagreement ht h (.succ .zero) (.var .zero)

theorem variable_queries : Proves [truth] queryUniform := by
  apply complete
  intro D a prem
  have ht := Chain.holds_truth.mp (prem truth (by simp))
  simp only [queryUniform,uniformSentence,Chain.holds_all,Chain.holds_imp]
  intro u b n h
  exact query_disagreement ht h (.var (.succ .zero)) (.var .zero)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
