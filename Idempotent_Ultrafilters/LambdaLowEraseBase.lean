module

public import Idempotent_Ultrafilters.LambdaNormal

/-!
# Erasing quantifiers outside the three low sorts

Locality restricts only the bound sorts of a formula. Higher-type subterms
are retained, and substitution into terms is unrestricted.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

def LocalForm : {Γ : Ctx} → Form Γ → Prop
  | _, .eq _ _ | _, .bot => True
  | _, .imp p q | _, .and p q => LocalForm p ∧ LocalForm q
  | _, .all σ p | _, .ex σ p => Small σ ∧ LocalForm p

instance small_decidable (σ : Ty) : Decidable (Small σ) := by
  unfold Small
  infer_instance

def erase : {Γ : Ctx} → Form Γ → Form Γ
  | _, .eq x y => .eq x y
  | _, .bot => .bot
  | _, .imp p q => .imp (erase p) (erase q)
  | _, .and p q => .and (erase p) (erase q)
  | _, .all σ p => if Small σ then .all σ (erase p) else .bot
  | _, .ex σ p => if Small σ then .ex σ (erase p) else .bot

variable {Γ Δ : Ctx} {p : Form Γ} {σ : Ty}

theorem LocalForm.fixed (h : LocalForm p) : erase p = p := by
  induction p with
  | eq | bot => rfl
  | imp _ _ ih jh | and _ _ ih jh => rw [erase,ih h.1,jh h.2]
  | all _ _ ih | ex _ _ ih => rw [erase,ite_eq_left h.1,ih h.2]

theorem erase_local (p : Form Γ) : LocalForm (erase p) := by
  induction p with
  | eq | bot => trivial
  | imp _ _ ih jh | and _ _ ih jh => exact ⟨ih,jh⟩
  | all σ p ih | ex σ p ih =>
    rw [erase]
    split
    · exact ⟨‹Small σ›,ih⟩
    · trivial

theorem erase_subst (p : Form Γ) (ρ : Subst Γ Δ) :
    erase (p.subst ρ) = (erase p).subst ρ := by
  induction p generalizing Δ with
  | eq | bot => rfl
  | imp _ _ ih jh | and _ _ ih jh => rw [Form.subst,erase,erase,Form.subst,ih,jh]
  | all σ p ih | ex σ p ih =>
    by_cases h : Small σ <;> simp only [Form.subst,erase,h,ite_true,ite_false,ih]

theorem erase_inst (p : Form (σ::Γ)) (x : Term Γ σ) :
    erase (p.inst x) = (erase p).inst x := erase_subst p _

theorem erase_wk (p : Form Γ) : erase (p.wk (τ := σ)) = (erase p).wk :=
  erase_subst p _

theorem erase_up (H : List (Form Γ)) (σ : Ty) :
    (up H σ).map erase = up (H.map erase) σ := by
  simp only [up,List.map_map,Function.comp_def,erase_wk]

theorem LocalForm.subst (h : LocalForm p) (ρ : Subst Γ Δ) : LocalForm (p.subst ρ) := by
  have a := erase_local (p.subst ρ)
  rwa [erase_subst,h.fixed] at a

theorem qf_local (h : QF p) : LocalForm p := by
  induction h with
  | eq | bot => trivial
  | imp _ _ ih jh | and _ _ ih jh => exact ⟨ih,jh⟩

theorem choice_local {q : Form (N :: R :: Γ)} (h : LocalForm q) :
    LocalForm (choice R q) :=
  ⟨⟨Or.inr (Or.inl rfl),Or.inl rfl,h⟩,
    Or.inr (Or.inr rfl),Or.inr (Or.inl rfl),h.subst (choose R)⟩

end Idempotent_Ultrafilters.Higher.Lambda.Low
