module

public import Idempotent_Ultrafilters.ArithmeticBaireFixed

/-! # Quantified sorts of the open-code scheme -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace Henkin.BaireScheme

open Chain

open Low

theorem projection_local : LocalForm projection :=
  ⟨Or.inr (Or.inl rfl),Or.inr (Or.inl rfl),Or.inl rfl,LocalForm.iff (p := .eq _ _) trivial ((arithmetic_local row_arithmetic).subst _)⟩

theorem statement_local {p : Form (N::R::Γ)} (a : LocalForm p) :
    LocalForm (statement p) := by
  have sn : Small N := Or.inl rfl
  have sr : Small R := Or.inr (Or.inl rfl)
  have d : LocalForm (p.subst insert) := a.subst _
  simp only [statement,isSet,upwards,dense,separate,initial,sound,hits,FixedTree.wordAt,
    greater,Form.neg,Form.or,lookup,LocalForm,sn,sr,d,true_and]

theorem closed_local {p : Form (N::R::Γ)} (a : LocalForm p) (l : ∀ σ ∈ Γ, Small σ) :
    LocalForm (close (statement p)) := close_local l (statement_local a)

end Henkin.BaireScheme

end Idempotent_Ultrafilters.Higher.Lambda
