module

public import Idempotent_Ultrafilters.LambdaChangeBase
public import Idempotent_Ultrafilters.LambdaTruthRows

/-! # Uniform disagreement without a global truth assumption -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {C : Chain} {e : Assignment C.tower Γ}

theorem query_without_truth {u : Term Γ F} (hu : C.Holds e (free u))
    (B : Term Γ R) (n : Term Γ N) :
    C.Holds e (disagreement u (holdsAt B.wk (.var .zero) n.wk)) := by
  by_cases h : C.frame.Truth
  · exact query_disagreement h hu B n
  have a := (Chain.free_of_holds hu).frameFree
  obtain ⟨X,b,m,d⟩ := Frame.missing a h (C.val e B)
    (Frame.Ranked.project a.toProjects _) (Frame.Ranked.flip a.toProjects _)
  rw [holds_disagreement]
  refine ⟨X,b,fun z => ?_⟩
  have p := z.mp m
  rw [Chain.holds_at,Chain.val_wk,Chain.val_var] at p
  obtain ⟨t,r,_⟩ := p
  change C.frame.Ranked (C.frame.joined (C.val e B) (embed C (repr C X))) t at r
  rw [embed_repr] at r
  exact d ⟨t,r⟩

theorem queries : Proves [] queryUniform := by
  apply complete
  intro D a _
  simp only [queryUniform,uniformSentence,Chain.holds_all,Chain.holds_imp]
  intro u b n h
  exact query_without_truth h (.var (.succ .zero)) (.var .zero)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
