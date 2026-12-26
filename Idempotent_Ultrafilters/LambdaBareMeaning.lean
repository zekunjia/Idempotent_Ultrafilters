module

public import Idempotent_Ultrafilters.LambdaBareRows

/-! # Agreement of the two formulations in the arithmetical model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

open CoreSearch Arith

theorem binaryTest_iff (e : ctx Γ) (x : R.den) :
    (binaryTest (Γ := Γ)).holds (e,x) ↔ (isSet (.var .zero)).holds (e,x) := by
  apply forall_congr'
  intro i
  erw [Form.holds_or]
  change ((x i : ℕ) = 0 ∨ (x i : ℕ) = 1) ↔ Nat.sub (x i) 1 = 0
  exact (show ∀ n : ℕ, n = 0 ∨ n = 1 ↔ n - 1 = 0 by intro n; omega) _

theorem mismatch_iff (u : Var Γ F) (p : Form (R::Γ)) (e : ctx Γ) :
    (mismatch u (p.expand defaultExpansion)).holds e ↔ (disagreement (.var u) p).holds e := by
  apply exists_congr
  intro x
  apply and_congr (binaryTest_iff _ _)
  erw [Form.holds_neg,Form.holds_neg,Form.holds_iff,Form.holds_iff,p.holds_expand]
  exact Iff.rfl

theorem apart_iff (u : Var Γ F) (p : Form (R::Γ)) (e : ctx Γ) :
    (apart u p).holds e ↔ (.imp (free (.var u)) (disagreement (.var u) p) : Form Γ).holds e := by
  exact imp_congr (freeness_iff ((Term.var u).interp e)) (mismatch_iff u p e)

theorem close_congr {p q : Form Γ} (h : ∀ e, p.holds e ↔ q.holds e) :
    (close p).holds () ↔ (close q).holds () := by
  induction Γ with
  | nil => exact h ()
  | cons t Γ ih =>
    exact ih (p := .all t p) (q := .all t q) (fun e => forall_congr' fun x => h (e,x))

theorem treeApart_iff (k : ℕ) : (treeApart k).holds () ↔ (treeSentence k).holds () :=
  close_congr (apart_iff (Γ := [R,F]) (.succ .zero)
    (evalAt k (.succ .zero) .zero .zero))

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
