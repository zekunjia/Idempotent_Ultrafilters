module

public import Idempotent_Ultrafilters.LambdaLowEraseBase
public import Idempotent_Ultrafilters.LambdaLowProof

/-! # Erasure and interpretation of three-sort derivations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

variable {rules : ArithmeticRules}

variable {Γ : Ctx} {H : List (Form Γ)} {p : Form Γ} {σ : Ty}

theorem equal_local (h : Small σ) (x y : Term Γ σ) : LocalForm (Equal σ x y) := by
  rcases h with rfl|rfl|rfl
  · trivial
  · exact ⟨Or.inl rfl,trivial⟩
  · exact ⟨Or.inr (Or.inl rfl),trivial⟩

theorem Derive.erased (d : Derive rules H p) : Derive rules (H.map erase) (erase p) := by
  induction d with
  | hyp h => exact .hyp (List.mem_map_of_mem h)
  | intro _ ih => exact .intro ih
  | mp _ _ ih jh => exact .mp ih jh
  | classical _ ih => exact .classical ih
  | conj _ _ ih jh => exact .conj ih jh
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | gen h _ ih =>
    rw [erase,ite_eq_left h]
    rw [erase_up] at ih
    exact .gen h ih
  | spec h x _ ih =>
    rw [erase,ite_eq_left h] at ih
    rw [erase_inst]
    exact .spec h x ih
  | witness h x _ ih =>
    rw [erase_inst] at ih
    rw [erase,ite_eq_left h]
    exact .witness h x ih
  | obtain h _ _ ih jh =>
    rw [erase,ite_eq_left h] at ih
    rw [List.map_cons,erase_up,erase_wk] at jh
    exact .obtain h ih jh
  | refl x => exact .refl x
  | replace h p _ _ ih jh =>
    rw [(equal_local h _ _).fixed] at ih
    rw [erase_inst] at jh ⊢
    exact .replace h (erase p) ih jh
  | defining q he => exact .defining q he
  | nonzero x => exact .nonzero x
  | injective x y => exact .injective x y
  | induction p h _ _ ih jh =>
    have hp := (qf_local h).fixed
    rw [erase_inst,hp] at ih
    rw [List.map_cons,erase_up,erase_subst,hp] at jh
    rw [erase,ite_eq_left (show Small N from Or.inl rfl),hp]
    exact .induction p h ih jh
  | ac p h =>
    rw [(choice_local (qf_local h)).fixed]
    exact .ac p h

private theorem contextual {x y : Term Γ σ} (q : Term (σ :: Γ) N) (d : Equation Γ x y rules) :
    Proof false H (.eq (q.inst x) (q.inst y)) rules := by
  have a := Proof.replace (full := false) (H := H) (.eq (q.inst x).wk q) (.defining d)
  change Proof false H (.eq ((q.inst x).wk.inst x) (q.inst x)) rules →
    Proof false H (.eq ((q.inst x).wk.inst y) (q.inst y)) rules at a
  rw [Term.drop_wk,Term.drop_wk] at a
  exact a (Proof.eqRefl _)

theorem Derive.toProves (d : Derive rules H p) : Proof false H p rules := by
  induction d with
  | hyp h => exact .hyp h
  | intro _ ih => exact .intro ih
  | mp _ _ ih jh => exact .mp ih jh
  | classical _ ih => exact .classical ih
  | conj _ _ ih jh => exact .conj ih jh
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | gen _ _ ih => exact .gen ih
  | spec _ x _ ih => exact .spec x ih
  | witness _ x _ ih => exact .witness x ih
  | obtain _ _ _ ih jh => exact .obtain ih jh
  | refl x => exact .refl x
  | replace _ p _ _ ih jh => exact .replace p ih jh
  | defining q he => exact contextual q he
  | nonzero x => exact .nonzero x
  | injective x y => exact .injective x y
  | induction p h _ _ ih jh => exact .induction p (.inr h) ih jh
  | ac p h => exact .ac p h.numerical (.inr ⟨rfl,h⟩)

end Idempotent_Ultrafilters.Higher.Lambda.Low
