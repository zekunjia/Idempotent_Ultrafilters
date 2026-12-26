module

public import Idempotent_Ultrafilters.LambdaCommonSchemes
public import Idempotent_Ultrafilters.LambdaBareLow

/-! # First-order disagreement with a single term expansion

This comparison uses the bounded binary test of the original syntax,
not an independent range assumption on the witnessing real.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Vocabulary

open Lambda Lambda.Henkin

variable {Γ : Ctx} {V : Vocabulary}

theorem close_expand (L : Expansion) (p : Form Γ) :
    (close p).expand L = close (p.expand L) := by
  induction Γ with
  | nil => rfl
  | cons t _ ih => exact ih (.all t p)

private theorem binary_number {A : Type} {M : Model A} (a : M.Arithmetic) (j : A) :
    M.Le j M.one ↔ j = M.zero ∨ j = M.one := by
  constructor
  · exact fun h => (a.split h).imp ((a.le_zero_iff _).mp) id
  rintro (rfl | rfl)
  · exact a.zero_le _
  exact a.le_self _

variable (k : V.Core)
include k

theorem expanded_binary_test {C : Chain .recursion} (e : Assignment C.tower (R::Γ)) :
    C.Holds e ((isSet (.var .zero)).expand V.expansion) ↔ C.Holds e binaryTest := by
  rw [isSet,Form.expand,Chain.holds_all,binaryTest,Chain.holds_all]
  apply forall_congr'
  intro i
  rw [Form.expand,Chain.holds_eq,expanded_binary,(V.implements C).as_sub k,
    Chain.holds_or,Chain.holds_eq,Chain.holds_eq,Chain.val_succ,Chain.val_zero]
  simp only [Term.expand,Chain.val_succ,Chain.val_zero]
  exact binary_number C.programs_arithmetic (apply C (embed C (e .zero)) (embed C i))

theorem expanded_disagreement {C : Chain .recursion} (e : Assignment C.tower Γ)
    (u : Var Γ F) (p : Form (R::Γ)) :
    C.Holds e ((disagreement (.var u) p).expand V.expansion) ↔
      C.Holds e (mismatch u (p.expand V.expansion)) := by
  rw [disagreement,Form.expand,Chain.holds_ex,mismatch,Chain.holds_ex]
  apply exists_congr
  intro x
  rw [Form.expand,Chain.holds_and,Chain.holds_and,expanded_binary_test k]
  exact Iff.rfl

theorem arithmetic_derivation {p : Form (R::Γ)} (a : Henkin.Arithmetic p) (u : Var Γ F) :
    Bare [] ((close (.imp (free (.var u)) (disagreement (.var u) p))).expand V.expansion) := by
  rw [close_expand]
  apply generalize_all
  apply (allLogic .recursion).complete
  intro C e _
  rw [Form.expand,Chain.holds_imp,expanded_free k,expanded_disagreement k]
  exact Chain.holds_imp.mp (Chain.proof (C := C) (e := e) (a.bare u V.expansion) (by simp))

theorem arithmetic_low (ctx : ∀ σ ∈ Γ, Small σ) {p : Form (R::Γ)} (a : Henkin.Arithmetic p)
    (u : Var Γ F) :
    Low.Derive .recursion []
      ((close (.imp (free (.var u)) (disagreement (.var u) p))).expand V.expansion) :=
  Low.conserve (by simp) (by simp) ((Low.arithmetic_closed_local ctx a (.var u)).expand _)
    (arithmetic_derivation k a u)

theorem fixed_derivation (n : ℕ) : Bare [] ((treeSentence n).expand V.expansion) :=
  arithmetic_derivation k (Γ := [R,F]) (evalAt_arithmetic n (.succ .zero) .zero .zero)
    (.succ .zero)

theorem fixed_low (n : ℕ) : Low.Derive .recursion [] ((treeSentence n).expand V.expansion) :=
  Low.conserve (by simp) (by simp) ((Low.treeSentence_local n).expand _) (fixed_derivation k n)

end Idempotent_Ultrafilters.Higher.PRCode.Vocabulary
