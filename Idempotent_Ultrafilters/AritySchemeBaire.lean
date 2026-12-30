module

public import Idempotent_Ultrafilters.AritySchemeComparison
public import Idempotent_Ultrafilters.ArithmeticBaireProof

/-!
# Simultaneous open codes for matrices with finite-arity programs

The three code witnesses precede both the input and the numerical
section. Only the projection comprehension instance is used.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.BaireScheme

open Chain PRCode PRCode.Vocabulary

variable {Γ Δ : Ctx} {C : Chain .recursion}

private theorem insert_subst (q : Form (N::R::Δ)) (ρ : Subst Δ Γ) :
    (q.subst insert).subst (Subst.lift (Subst.lift (Subst.lift
      (Subst.lift (Subst.lift ρ))))) =
    (q.subst (Subst.lift (Subst.lift ρ))).subst insert := by
  rw [Form.subst_subst,Form.subst_subst]
  congr 1
  funext _ v
  match v with
  | .zero | .succ .zero => rfl
  | .succ (.succ w) =>
    change (ρ w).wk.wk.wk.wk.wk =
      ((ρ w).wk.wk).subst (Subst.lift (Subst.lift (fun x => .var x.succ.succ.succ)))
    rw [Term.wk_subst,Term.wk_subst]
    have e : (((ρ w).wk (τ := R)).wk (τ := R)).wk (τ := R) =
        (ρ w).subst (fun x => .var x.succ.succ.succ) := by
      rw [Term.wk_eq_subst,Term.wk_eq_subst,Term.wk_eq_subst,
        Term.subst_subst,Term.subst_subst]
      rfl
    rw [e]

private theorem statement_subst (q : Form (N::R::Δ)) (ρ : Subst Δ Γ) :
    (statement q).subst ρ = statement (q.subst (Subst.lift (Subst.lift ρ))) := by
  simp only [statement,sound,Form.neg,Form.subst,insert_subst]
  rfl

private theorem specialize_closed {p : Form Γ} (h : C.Holds C.emptyAssignment (close p))
    (e : Assignment C.tower Γ) : C.Holds e p := by
  induction Γ with
  | nil =>
    have he : @e = @C.emptyAssignment := by funext t x; cases x
    subst e
    exact h
  | cons t Γ ih =>
    have r := holds_all.mp (ih (p := .all t p) h (fun v => e v.succ)) (e .zero)
    have he : @Assignment.cons C.tower Γ t (e .zero) (fun v => e v.succ) = @e := by
      funext _ v
      cases v <;> rfl
    rwa [he] at r

private theorem change_matrix (e : Assignment C.tower Γ) {p q : Form (N::R::Γ)}
    (h : ∀ g, C.Holds g (q.expand language) ↔ C.Holds g (p.expand language)) :
    C.Holds e ((statement q).expand language) ↔ C.Holds e ((statement p).expand language) := by
  simp only [statement,sound,Form.neg,Form.expand,holds_ex,holds_and,holds_imp,holds_all,
    Form.expand_subst,holds_subst,h]

theorem vector_fixed_recursion {p : Form (N::R::Γ)} (a : VectorArithmetic p) :
    Bare [projection.expand language] ((close (statement p)).expand language) := by
  obtain ⟨S,h⟩ := (Arity.factor a).exists
  obtain ⟨Δ,ρ,d⟩ := Arity.available S Γ
  obtain ⟨q,hq,eq⟩ := h ((d.lift (σ := R)).lift (σ := N))
  have b := fixed_recursion labels_tree.toWordOps hq
  rw [close_expand] at b ⊢
  apply (allLogic .recursion).complete
  intro (D : Chain .recursion) e prem
  have he : @e = @D.emptyAssignment := by funext t x; cases x
  subst e
  apply universal
  intro g
  have v := specialize_closed (C := D) (p := (statement q).expand language)
    (Chain.proof b prem) (g.pull (Subst.expand language ρ))
  rw [← holds_subst,← Form.expand_subst,statement_subst] at v
  exact (change_matrix g (eq D)).mp v

theorem vector_fixed_codes {p : Form (N::R::Γ)} (a : VectorArithmetic p) (l : Strict.SmallCtx Γ) :
    Derived projection (close (statement p)) :=
  translate (closed_local a.localForm l) projection_local (vector_fixed_recursion a)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.BaireScheme
