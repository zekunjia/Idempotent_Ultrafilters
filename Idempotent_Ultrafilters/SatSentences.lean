module

public import Idempotent_Ultrafilters.SatConflict
public import Idempotent_Ultrafilters.SatReading
public import Idempotent_Ultrafilters.LambdaEnriched

/-! # Closed disagreement sentences for assignments and bounded evaluations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Chain Frame

variable {C : Chain} {e : Assignment C.tower Γ}

theorem Chain.Framed.satisfies_disagreement {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
    (v : C.Framed indexed) [v.model.SyntaxLaws] [v.model.DomainLaws] [v.model.Odd]
    {e : Assignment C.tower Γ} {u : Term Γ F} (hu : C.Free (C.val e u))
    (B : Term Γ R) (n : Term Γ N) (d : C.Holds e (isCode n)) :
    C.Holds e (disagreement u (satisfied B.wk (.var .zero) n.wk)) := by
  have h := v.holds_isCode n |>.mp d
  obtain ⟨X,b,k⟩ := Opposes.conflict (v.tests hu).opposite (C.val e B) (C.val e n)
  rw [v.holds_disagreement]
  refine ⟨X,b,?_⟩
  have q : v.model.Valid (C.val (Assignment.cons (repr C X) e) n.wk) := by rwa [val_wk]
  rw [v.holds_satisfied _ _ _ q,val_wk,val_wk,val_var]
  change ¬ (_ ↔ asserts (C := v.model) _ _ (embed C (repr C X)))
  rwa [embed_repr]

theorem satisfies_disagreement {u : Term Γ F} (hu : C.Free (C.val e u))
    (B : Term Γ R) (n : Term Γ N) (d : C.Holds e (isCode n)) :
    C.Holds e (disagreement u (satisfied B.wk (.var .zero) n.wk)) :=
  C.indexedFrame.satisfies_disagreement hu B n d

def codedQueries : Form [] :=
  let w : Term [N,R,F] F := .var (.succ (.succ .zero))
  let p : Form [R,N,R,F] := satisfied (.var (.succ (.succ .zero))) (.var .zero) (.var (.succ .zero))
  .all F (.imp (free (.var .zero)) (.all R (.all N
    (.imp (isCode (.var .zero)) (disagreement w p)))))

theorem Chain.Framed.coded {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
    (v : C.Framed indexed) [v.model.SyntaxLaws] [v.model.DomainLaws] [v.model.Odd]
    (e : Assignment C.tower []) : C.Holds e codedQueries := by
  simp only [codedQueries,holds_all,holds_imp]
  intro u hu b n d
  apply v.satisfies_disagreement (u := (.var (.succ (.succ .zero))))
    _ (.var (.succ .zero)) (.var .zero) d
  exact free_of_holds hu

theorem coded_queries : Proves [] codedQueries :=
  complete fun D a _ => D.indexedFrame.coded a

theorem trees_from_satisfaction : Proves [truthSets] boundedTreeUniform := by
  apply complete
  intro D a prem
  have hs := holds_truthSets.mp (prem truthSets (by simp))
  simp only [boundedTreeUniform,uniformSentence,holds_all,holds_imp]
  intro u c n h
  have ht := hs.truth (free_of_holds h).frameFree.toProjects
  have p : D.Holds a boundedTreeUniform :=
    Chain.proof bounded_trees (by
      intro q hq
      rw [List.mem_singleton.mp hq]
      exact holds_truth.mpr ht)
  simp only [boundedTreeUniform,uniformSentence,holds_all,holds_imp] at p
  exact p u c n h

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
