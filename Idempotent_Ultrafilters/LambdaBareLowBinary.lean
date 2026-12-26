module

public import Idempotent_Ultrafilters.LambdaBareBinary
public import Idempotent_Ultrafilters.LambdaLowCore
public import Idempotent_Ultrafilters.LambdaLowSentences

/-! # Three-sort binary comprehension -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open CoreSearch Henkin

theorem bare_binary (ctx : ∀ t ∈ Γ, Small t) (u : Var Γ F) {p : Form (N::Γ)}
    (hp : Numerical p) : Derive .recursion [freeness u] (binaryCA p) := by
  refine conserve ctx ?_ ?_ (binary_comprehension u hp)
  · intro r h
    obtain rfl := List.mem_singleton.mp h
    exact freeness_local u
  have sn : Small N := .inl rfl
  have sr : Small R := .inr (.inl rfl)
  have he : LocalForm (insertAt R p) := numerical_local (hp.subst _)
  refine ⟨sr,?_,sn,⟨trivial,he⟩,he,trivial⟩
  simp only [binaryTest,Form.or,Form.neg,LocalForm,sn,true_and]

end Idempotent_Ultrafilters.Higher.Lambda.Low
