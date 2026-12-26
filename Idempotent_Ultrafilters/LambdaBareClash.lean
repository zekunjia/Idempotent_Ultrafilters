module

public import Idempotent_Ultrafilters.LambdaBareReject
public import Idempotent_Ultrafilters.LambdaBareFlip
public import Idempotent_Ultrafilters.LambdaBareFilter

/-! # No free ultrafilter agrees with an internal open representation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

variable [C.Selects]

namespace Chain.Covered

variable {e : Assignment C.tower Γ} {u : Var Γ F} {P : C.Num → Elem C R → Prop}

theorem disagree (h : C.Covered P) (d : C.Holds e (CoreSearch.freeness u)) (i : C.Num) :
    ∃ x : Elem C R, C.Binary x ∧ ¬ (apply C (embed C (e u)) x = C.zero ↔ P i x) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨p,_,dec⟩ := a.decides i C.zero
  obtain ⟨x,y,b,c,f,g,h,k,op⟩ := (a.family i).twins p
  have same : P i x ↔ P i y := by
    rw [ha i x b h,ha i y c k]
    rcases dec with s|s
    · exact iff_of_true ⟨p,f,s⟩ ⟨p,g,s⟩
    exact iff_of_false (fun ⟨_,e,r⟩ => a.excludes f e s r) (fun ⟨_,e,r⟩ => a.excludes g e s r)
  by_cases t : apply C (embed C (e u)) x = C.zero ↔ P i x
  · refine ⟨y,c,fun v => ?_⟩
    have opp := filter_opposite d x y (C.fst p) op
    have bad := (v.trans (same.symm.trans t.symm)).trans opp
    exact iff_not_self bad
  exact ⟨x,b,t⟩

end Chain.Covered

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
