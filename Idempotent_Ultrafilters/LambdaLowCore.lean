module

public import Idempotent_Ultrafilters.LambdaCoreComprehension
public import Idempotent_Ultrafilters.LambdaLowTransfer

/-! # Restriction to three sorts without enabling indexed equations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open CoreSearch Henkin

theorem numerical_local {p : Form Γ} (h : Numerical p) : LocalForm p := by
  induction h with
  | eq | bot => trivial
  | imp _ _ ih jh | and _ _ ih jh => exact ⟨ih,jh⟩
  | all _ ih | ex _ ih => exact ⟨Or.inl rfl,ih⟩

theorem LocalForm.expand (L : Expansion) {p : Form Γ} (h : LocalForm p) : LocalForm (p.expand L) := by
  induction p with
  | eq | bot => trivial
  | imp _ _ ih jh | and _ _ ih jh => exact ⟨ih h.1,jh h.2⟩
  | all _ _ ih | ex _ _ ih => exact ⟨h.1,ih h.2⟩

theorem freeness_local (u : Var Γ F) : LocalForm (freeness u) := by
  have r : Small R := Or.inr (.inl rfl)
  have n : Small N := Or.inl rfl
  refine ⟨?_,?_⟩
  · simp only [requirements,Form.or,Form.neg,mem,later,Search.isZero,LocalForm,r,n,true_and]
  simp only [mem,LocalForm,r,true_and]

theorem bare_search : Derive .recursion [] statement :=
  conserve (by simp) (by simp)
    ⟨Or.inr (.inr rfl),freeness_local _,Or.inr (.inr rfl),
      Or.inr (.inl rfl),⟨Or.inl rfl,trivial⟩,trivial⟩ CoreSearch.free_implies_search

theorem bare_comprehension (ctx : ∀ t ∈ Γ, Small t) (u : Var Γ F)
    {p : Form (N::Γ)} (hp : Numerical p) :
    Derive .recursion [freeness u] (CA p) := by
  refine conserve ctx ?_ ?_ (free_comprehension (u := u) first hp)
  · intro q h
    obtain rfl := List.mem_singleton.mp h
    exact freeness_local u
  have e : LocalForm (insertAt R p) := numerical_local (hp.subst _)
  exact ⟨.inr (.inl rfl),.inl rfl,⟨trivial,e⟩,e,trivial⟩

theorem bare_no_satisfaction : ¬ Derive .recursion [] (underFree (truthSets.expand defaultExpansion)) :=
  fun d => CoreSearch.no_satisfaction false d.toProves

end Idempotent_Ultrafilters.Higher.Lambda.Low
