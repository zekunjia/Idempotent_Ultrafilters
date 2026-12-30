module

public import Idempotent_Ultrafilters.ArityCompileTransfer

/-!
# A fixed-height compiler for arithmetic of arbitrary finite arity

Each label expression takes an address together with the original
parameters, never the tested real. Its only higher-type inputs are
reads of real parameters. The same expression works in the standard
interpretation and the two internal presentations.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.VectorArithmetic

open TreeCode

variable {Γ : Ctx} {p : Form (R::Γ)}

theorem compile (hp : VectorArithmetic p) :
    ∃ k : ℕ, ∃ t : Term (N::Γ) N, VectorTerm t ∧
      Bare [] ((statement p k t.lam).expand language) := by
  classical
  obtain ⟨S,h⟩ := (Arity.factor hp).exists
  obtain ⟨Δ,ρ,d⟩ := Arity.available S Γ
  obtain ⟨q,r,e⟩ := h (d.lift (σ := R))
  obtain ⟨k,t,a,b⟩ := r.compile
  exact ⟨k,t.subst (Subst.lift ρ),(d.lift (σ := N)).specialize a,Arity.specialize ρ b e⟩

private theorem local_statement (hp : VectorArithmetic p) (k : ℕ) (c : Term Γ R) :
    Low.LocalForm (statement p k c) := by
  have ev : Arithmetic (evalAt (Γ := R::R::Γ) k .zero (.succ .zero) .zero) :=
    evalAt_arithmetic _ _ _ .zero
  exact ⟨.inr (.inl rfl),⟨.inl rfl,trivial⟩,
    Low.LocalForm.iff ((Low.arithmetic_local ev).subst _) hp.localForm⟩

theorem compile_presented (hp : VectorArithmetic p) (ctx : Strict.SmallCtx Γ) :
    ∃ k : ℕ, ∃ t : Term (N::Γ) N, VectorTerm t ∧
      Strict.Derive [] (Strict.present (statement p k t.lam)) ∧
      SK.Derive [] (SK.present (statement p k t.lam)) ∧
      ∀ γ : Lambda.ctx Γ, ∀ x : R.den, (∀ i : ℕ, Nat.le (x i) 1) →
        (FixedTree.evaluate k (t.lam.interp γ) x 0 ↔ p.holds (γ,x)) := by
  obtain ⟨k,t,a,d⟩ := hp.compile
  have low := Low.conserve ctx (by simp) ((hp.local_statement k _).expand _) d
  exact ⟨k,t,a,Strict.normalize low,SK.compile d,TreeCode.standard d⟩

theorem compile_standard (hp : VectorArithmetic p) {α : Type} [Primcodable α]
    (γ : α → ctx Γ) (hn : ∀ v : Var Γ N, Primrec (β := ℕ) (fun a => v.interp (γ a)))
    (hr : ∀ v : Var Γ R, Primrec₂ (σ := ℕ) (fun a (i : ℕ) => v.interp (γ a) i)) :
    ∃ k : ℕ, ∃ c : α → ℕ → ℕ, Primrec₂ c ∧
      ∀ a, ∀ x : R.den, (∀ i : ℕ, Nat.le (x i) 1) →
        (FixedTree.evaluate k (c a) x 0 ↔ p.holds (γ a,x)) := by
  obtain ⟨k,t,h,d⟩ := hp.compile
  refine ⟨k,fun a i => t.interp (γ a,i),?_,fun a => TreeCode.standard d (γ a)⟩
  apply Primrec.to₂ (f := fun v : α × ℕ => (show ℕ from t.interp (γ v.1,v.2)))
  apply h.primrec (fun v : α × ℕ => (γ v.1,v.2))
  · intro v
    cases v with
    | zero => exact Primrec.snd
    | succ v => exact (hn v).comp Primrec.fst
  · intro v
    cases v with
    | succ v => exact ((hr v).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

theorem primrec_code {p : Form [R]} (hp : VectorArithmetic p) :
    ∃ k : ℕ, ∃ c : ℕ → ℕ, Primrec c ∧
      ∀ x : R.den, (∀ i : ℕ, Nat.le (x i) 1) →
        (FixedTree.evaluate k c x 0 ↔ p.holds ((),x)) := by
  obtain ⟨k,c,h,d⟩ := hp.compile_standard (fun _ : Unit => ())
    (fun v => nomatch v) (fun v => nomatch v)
  exact ⟨k,c (),h.comp (Primrec.const ()) Primrec.id,d ()⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.VectorArithmetic
