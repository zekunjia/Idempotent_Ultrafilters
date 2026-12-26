module

public import Idempotent_Ultrafilters.LambdaStrictInstances
public import Idempotent_Ultrafilters.LambdaLowEraseBase
public import Idempotent_Ultrafilters.LambdaStrictTransferProof
public import Idempotent_Ultrafilters.LambdaStrictDefining

/-! # Eliminating abbreviations in formulas and equation instances -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

theorem reduced_equation {x y : Term Γ σ} (q : Term (σ :: Γ) N)
    (p : Equation Γ x y .recursion) : Conv (reduce (q.inst x)) (reduce (q.inst y)) := by
  have k : Along Term.var (run x seed) (run y seed) := by
    intro A B s t u a b c z
    exact Match.equation (Match.pull seed_match a b z) c p
  have h := (Match.eval (Match.push seed_match k) Map.id q).2
  change Conv (eval (q.inst x) seed) (eval (q.inst y) seed)
  rw [eval_inst,eval_inst]
  exact (show ∀ a b : Term Γ N, Conv (a.subst Term.var) b → Conv a b from
    fun a b e => by rwa [Term.subst_id] at e) _ _ h

def translate : {Γ : Ctx} → Form Γ → Form Γ
  | _, .eq x y => .eq (reduce x) (reduce y)
  | _, .bot => .bot
  | _, .imp p q => .imp (translate p) (translate q)
  | _, .and p q => .and (translate p) (translate q)
  | _, .all t p => if Small t then .all t (translate p) else .bot
  | _, .ex t p => if Small t then .ex t (translate p) else .bot

theorem translate_legal (p : Form Γ) : Legal (translate p) := by
  induction p with
  | eq => exact .eq (reduce_fit (.inl rfl)) (reduce_fit (.inl rfl))
  | bot => exact .bot
  | imp _ _ ih jh => exact .imp ih jh
  | and _ _ ih jh => exact .and ih jh
  | all t p ih =>
    rw [translate]
    split
    · exact .all (by assumption) ih
    · exact .bot
  | ex t p ih =>
    rw [translate]
    split
    · exact .ex (by assumption) ih
    · exact .bot

theorem translate_qf {p : Form Γ} (a : QF p) : QF (translate p) := by
  induction a with
  | eq => exact .eq ..
  | bot => exact .bot
  | imp _ _ ih jh => exact .imp ih jh
  | and _ _ ih jh => exact .and ih jh

theorem Parallel.reduce_term {r s : Subst Γ Δ} (h : Parallel r s) (x : Term Γ N) :
    Conv (reduce (x.subst s)) ((reduce x).subst r) := by
  change Conv (eval (x.subst s) seed) _
  rw [eval_subst]
  exact (Match.eval h.2 h.1 x).2.symm

theorem Parallel.form {r s : Subst Γ Δ} (h : Parallel r s) (p : Form Γ) :
    EqForm (translate (p.subst s)) ((translate p).subst r) := by
  induction p generalizing Δ with
  | eq x y => exact .eq (h.reduce_term x) (h.reduce_term y)
  | bot => exact .bot
  | imp _ _ ih jh => exact .imp (ih h) (jh h)
  | and _ _ ih jh => exact .and (ih h) (jh h)
  | all t p ih =>
    simp only [Form.subst,translate]
    split
    · exact .all (by assumption) (ih h.lift)
    · exact .bot
  | ex t p ih =>
    simp only [Form.subst,translate]
    split
    · exact .ex (by assumption) (ih h.lift)
    · exact .bot

end Idempotent_Ultrafilters.Higher.Lambda.Strict
