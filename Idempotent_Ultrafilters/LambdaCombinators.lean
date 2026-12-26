module

public import Idempotent_Ultrafilters.LambdaValueOps

/-! # Closed typed combinators in the quotient model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain

variable {rules : ArithmeticRules}

variable (C : Chain rules) {σ τ υ : Ty}

def k (σ τ : Ty) : Elem C (σ ⇒ₜ τ ⇒ₜ σ) :=
  C.val C.emptyAssignment (Term.K σ τ)

def s (σ τ υ : Ty) : Elem C ((σ ⇒ₜ τ ⇒ₜ υ) ⇒ₜ (σ ⇒ₜ τ) ⇒ₜ σ ⇒ₜ υ) :=
  C.val C.emptyAssignment (Term.S σ τ υ)

def ident (σ : Ty) : Elem C (σ ⇒ₜ σ) :=
  C.val C.emptyAssignment (.lam (.var .zero))

theorem k_app (x : Elem C σ) (y : Elem C τ) :
    apply C (apply C (C.k σ τ) x) y = x := by
  obtain ⟨a,rfl⟩ := embed_surjective C _ x
  obtain ⟨b,rfl⟩ := embed_surjective C _ y
  rw [k,Term.K,val_lam,val_lam]
  rfl

theorem s_app (f : Elem C (σ ⇒ₜ τ ⇒ₜ υ)) (g : Elem C (σ ⇒ₜ τ)) (x : Elem C σ) :
    apply C (apply C (apply C (C.s σ τ υ) f) g) x =
      apply C (apply C f x) (apply C g x) := by
  obtain ⟨a,rfl⟩ := embed_surjective C _ f
  obtain ⟨b,rfl⟩ := embed_surjective C _ g
  obtain ⟨c,rfl⟩ := embed_surjective C _ x
  rw [s,Term.S,val_lam,val_lam,val_lam]
  rfl

theorem ident_app (x : Elem C σ) : apply C (C.ident σ) x = x := by
  obtain ⟨a,rfl⟩ := embed_surjective C _ x
  rw [ident,val_lam]
  rfl

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain
