module

public import Idempotent_Ultrafilters.LambdaCompileTrees
public import Idempotent_Ultrafilters.LambdaSound

/-!
# Primitive recursive code functions for numerical parameters

When parameter values vary primitive recursively with a numerical input,
one code function works uniformly in that input and the tree address.
The tested real is never used in forming the code.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ : Ctx} {α : Type} [Primcodable α]

theorem ArTerm.primrec {t : Term Γ N} (ht : ArTerm t) (γ : α → ctx Γ)
    (hn : ∀ v : Var Γ N, Primrec (β := ℕ) (fun a => v.interp (γ a)))
    (hr : ∀ v : Var Γ R, Primrec₂ (σ := ℕ) (fun a (i : ℕ) => v.interp (γ a) i)) :
    Primrec (β := ℕ) fun a => t.interp (γ a) := by
  induction ht with
  | var v => exact hn v
  | zero => exact Primrec.const 0
  | succ _ ih => exact Primrec.succ.comp ih
  | prim h _ ih => exact h.comp ih
  | bin h _ _ ih jh => exact h.comp ih jh
  | read v _ ih => exact (hr v).comp Primrec.id ih

theorem TreeCode.standard {p : Form (R::Γ)} {k : ℕ} {c : Term Γ R}
    (d : Bare [] ((statement p k c).expand language)) (γ : ctx Γ) (x : R.den)
    (hx : ∀ i : ℕ, Nat.le (x i) 1) :
    FixedTree.evaluate k (c.interp γ) x 0 ↔ p.holds (γ,x) := by
  have z := (Form.holds_expand language _ γ).mp (d.sound γ (fun _ h => (List.not_mem_nil h).elim))
  have h := z x
  have b : (isSet (.var .zero)).holds (γ,x) := fun i => Nat.sub_eq_zero_of_le (hx i)
  have e := (Form.holds_iff _ _ _).mp (h b)
  rw [Form.holds_inst (Γ := R::Γ) (τ := R) _ _ (γ,x),c.interp_wk (τ := R) γ x] at e
  exact (evalAt_iff (Γ := R::R::Γ) k .zero (.succ .zero) .zero ((γ,x),c.interp γ)).symm.trans e

theorem Arithmetic.compile_standard {p : Form (R::Γ)} (hp : Arithmetic p)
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

theorem Arithmetic.primrec_code {p : Form [R]} (hp : Arithmetic p) :
    ∃ k : ℕ, ∃ c : ℕ → ℕ, Primrec c ∧
      ∀ x : R.den, (∀ i : ℕ, Nat.le (x i) 1) →
        (FixedTree.evaluate k c x 0 ↔ p.holds ((),x)) := by
  obtain ⟨k,c,h,d⟩ := hp.compile_standard (fun _ : Unit => ())
    (fun v => nomatch v) (fun v => nomatch v)
  exact ⟨k,c (),h.comp (Primrec.const ()) Primrec.id,d ()⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
