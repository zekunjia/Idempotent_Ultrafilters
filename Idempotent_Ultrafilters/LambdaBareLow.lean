module

public import Idempotent_Ultrafilters.LambdaBareRows
public import Idempotent_Ultrafilters.LambdaLowCore
public import Idempotent_Ultrafilters.LambdaLowSentences

/-! # Positive disagreement in the recursion-only three-sort calculus -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Henkin CoreSearch

theorem apart_local (u : Var Γ F) {a : Form (R::Γ)} (ha : LocalForm a) :
    LocalForm (apart u a) := by
  have sr : Small R := Or.inr (.inl rfl)
  have sn : Small N := Or.inl rfl
  refine ⟨freeness_local u,sr,?_,LocalForm.iff (p := mem (.var (.succ u)) (.var .zero))
    trivial (ha.expand defaultExpansion),trivial⟩
  simp only [binaryTest,Form.or,Form.neg,LocalForm,sn,true_and]

theorem bare_arithmetic (h : ∀ t ∈ Γ, Small t) {p : Form (R::Γ)}
    (a : Henkin.Arithmetic p) (u : Var Γ F) :
    Derive .recursion [] (close (apart u p)) :=
  conserve (by simp) (by simp) (close_local h (apart_local u (arithmetic_local a)))
    (a.bare_closed u)

theorem bare_trees (k : ℕ) : Derive .recursion [] (treeApart k) :=
  bare_arithmetic (Γ := [R,F]) (by
    intro t h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl))
    (evalAt_arithmetic k (.succ .zero) .zero .zero) (.succ .zero)

end Idempotent_Ultrafilters.Higher.Lambda.Low
