module

public import Idempotent_Ultrafilters.LambdaBareFilter
public import Idempotent_Ultrafilters.LambdaBareTests
public import Idempotent_Ultrafilters.LambdaCoreMaximum

/-! # Comparing two intersection terms on arbitrary internal inputs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

open CoreSearch

namespace Chain

variable {e : Assignment C.tower Γ}

theorem val_largest (x y : Term Γ N) :
    C.val e (largest x y) = C.zero ↔ C.val e x = C.zero ∧ C.val e y = C.zero := by
  rw [largest,val_add,plus_eq_zero,val_recursor]
  apply and_congr_right
  intro hx
  rw [hx,recurse_zero]

theorem val_intersection (x y : Term Γ R) (i : C.Num) :
    apply C (C.val e (intersection x y)) i = C.zero ↔
      apply C (C.val e (meet x y)) i = C.zero := by
  rw [val_meet]
  obtain ⟨a,rfl⟩ := embed_surjective C N i
  rw [intersection,val_lam,val_largest,val_app,val_app,val_wk,val_wk]
  rfl

open Classical

theorem val_flip (x : Term Γ N) :
    C.val e (CoreSearch.flip x) = C.indicator (C.val e x ≠ C.zero) := by
  rw [CoreSearch.flip,val_recursor,indicator]
  rcases C.cases_num (C.val e x) with h|⟨i,h⟩
  · rw [h,recurse_zero,Search.one,val_succ,val_zero]
    simp [one]
  rw [h,recurse_succ,ite_eq_left (C.succ_ne_zero i)]
  obtain ⟨v,rfl⟩ := embed_surjective C N i
  obtain ⟨w,hw⟩ := embed_surjective C N
    (apply C (C.recurse (C.val e Search.one) (C.val e stop)) (embed C v))
  rw [← hw,stop,val_lam,val_lam,val_zero]

theorem normalized (x : Term Γ R) (i : C.Num) :
    apply C (C.val e (opposite (opposite x))) i = C.indicator (apply C (C.val e x) i = C.zero) := by
  obtain ⟨w,rfl⟩ := embed_surjective C N i
  rw [opposite,val_lam,val_flip,val_app,val_wk]
  apply congrArg (C.indicator)
  exact propext ((not_congr (val_opposite (e := e) x (embed C w))).trans not_not)

theorem same_answer {u : Var Γ F} (d : C.Holds e (freeness u)) (x y : Term Γ R)
    (h : ∀ i, apply C (C.val e x) i = C.zero ↔ apply C (C.val e y) i = C.zero) :
    apply C (embed C (e u)) (C.val e x) = apply C (embed C (e u)) (C.val e y) := by
  have a := (holds_and.mp (holds_and.mp (holds_and.mp d).2).2).2
  have n (z : Term Γ R) := holds_eq.mp (holds_all.mp a (e.eval z))
  have nx := n x
  have ny := n y
  rw [val_app,val_app] at nx ny
  refine nx.trans (Eq.trans ?_ ny.symm)
  apply congrArg (apply C (embed C (e u)))
  apply Chain.funext
  intro i
  rw [normalized,normalized]
  exact congrArg C.indicator (propext (h i))

end Chain

theorem maximum_answer (u : Var Γ F) (x y : Term Γ R) :
    Bare [freeness u] (.eq (.app (.var u) (intersection x y)) (.app (.var u) (meet x y))) := by
  apply (allLogic .recursion).complete
  intro M e h
  have hu : M.Holds e (freeness u) := h _ (List.mem_cons_self ..)
  exact Chain.holds_eq.mpr (Chain.same_answer (C := M) (e := e) (u := u) hu
    (intersection x y) (meet x y) (Chain.val_intersection (C := M) (e := e) x y))

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
