module

public import Idempotent_Ultrafilters.ArityCompileFactor

/-!
# Specializing a fixed-height compiler certificate

The input real is kept bound, while temporary real parameters are
instantiated by closed programs. Correctness is transported in every
deciding chain, with no standardness condition on parameter values.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Arity

open Chain TreeCode

variable {Γ Δ : Ctx} {C : Chain .recursion} {σ : Ty}

private theorem read_statement (p : Form (R::Γ)) (k : ℕ) (c : Term Γ R)
    (e : Assignment C.tower Γ) :
    C.Holds e ((statement p k c).expand language) ↔
      ∀ x : Thread C.tower R, C.labelsFrame.Bits (embed C x) →
        (Eval C (embed C x) (apply C (C.val e (c.expand language))) k C.zero ↔
          C.Holds (Assignment.cons x e) (p.expand language)) := by
  rw [statement,Form.expand,holds_all]
  apply forall_congr'
  intro x
  have h (u v : Form (R::Γ)) :
      (u.iff v).expand language = (u.expand language).iff (v.expand language) := rfl
  rw [Form.expand,holds_imp,expanded_set,h,holds_iff,Form.expand_inst,holds_inst,
    evaluate_iff,Term.expand_wk]
  change (C.labelsFrame.Bits (embed C x) →
    (Eval C (embed C x) (apply C (C.val (Assignment.cons x e) (c.expand language).wk))
      k C.zero ↔ C.Holds (Assignment.cons x e) (p.expand language))) ↔ _
  rw [val_wk]

private theorem pull_value (e : Assignment C.tower Γ) (ρ : Subst Δ Γ) (t : Term Δ σ) :
    C.val e (t.subst ρ) = C.val (e.pull ρ) t := by
  apply (embed_eq C).mpr
  apply Filter.Eventually.of_forall
  intro n
  change C.At n (Equal σ ((t.subst ρ).subst (e.atStage n))
    (t.subst (Assignment.atStage (e.pull ρ) n)))
  rw [Term.subst_subst]
  exact .refl _

private theorem extend_pull (e : Assignment C.tower Γ) (ρ : Subst Δ Γ)
    (x : Thread C.tower R) (q : Form (R::Δ)) :
    C.Holds (Assignment.cons x (e.pull (Subst.expand language ρ))) (q.expand language) ↔
    C.Holds (Assignment.cons x e) ((q.subst (Subst.lift ρ)).expand language) := by
  rw [Form.expand_subst,Subst.expand_lift,holds_subst]
  apply holds_congr
  intro σ v
  cases v with
  | zero => rfl
  | succ v => exact (val_wk (C := C) (e := e) ((ρ v).expand language) x).symm

theorem specialize {p : Form (R::Γ)} {q : Form (R::Δ)}
    (ρ : Subst Δ Γ) {k : ℕ} {c : Term Δ R}
    (d : Bare [] ((statement q k c).expand language))
    (h : ∀ C : Chain .recursion, ∀ e : Assignment C.tower (R::Γ),
      C.Holds e ((q.subst (Subst.lift ρ)).expand language) ↔ C.Holds e (p.expand language)) :
    Bare [] ((statement p k (c.subst ρ)).expand language) := by
  apply (allLogic .recursion).complete
  intro (C : Chain .recursion) e _
  rw [read_statement,Term.expand_subst,pull_value]
  have t : C.Holds (e.pull (Subst.expand language ρ)) ((statement q k c).expand language) :=
    Chain.proof d (by simp)
  rw [read_statement] at t
  intro x hx
  exact (t x hx).trans ((extend_pull e ρ x q).trans (h C _))

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Arity
