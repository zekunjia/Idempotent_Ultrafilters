module

public import Idempotent_Ultrafilters.LambdaFrame
public import Idempotent_Ultrafilters.LambdaInvariance
public import Idempotent_Ultrafilters.LambdaRankedBase

/-!
# Interpreting the uniform ranked-truth sentence

The recursion on formulas is external. Assignment codes, quantifiers,
and both indices of the table range over the entire model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain

open Frame

variable {C : Chain} {Γ : Ctx} {e : Assignment C.tower Γ}

theorem Framed.val_pair {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
    {e : Assignment C.tower Γ} (d : C.Framed indexed) (r z : Term Γ N) :
    C.val e (Lambda.pair r z) = d.model.pair (C.val e r) (C.val e z) := rfl

theorem Framed.holds_lookup {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
    {e : Assignment C.tower Γ} (d : C.Framed indexed) (t : Term Γ R) (r z : Term Γ N) :
    C.Holds e (lookup t r z) ↔ d.model.column (C.val e t) (C.val e r) (C.val e z) :=
  holds_eq

theorem val_pair (r z : Term Γ N) :
    C.val e (Lambda.pair r z) = C.frame.pair (C.val e r) (C.val e z) :=
  C.indexedFrame.val_pair _ _

theorem holds_lookup (t : Term Γ R) (r z : Term Γ N) :
    C.Holds e (lookup t r z) ↔ C.frame.column (C.val e t) (C.val e r) (C.val e z) :=
  C.indexedFrame.holds_lookup _ _ _

theorem holds_row (p : Internal.Jump.Formula) (t : Term Γ R) (r z : Term Γ N) :
    C.Holds e (row p t r z) ↔ C.frame.jump (C.frame.column (C.val e t) (C.val e r)) p (C.val e z) := by
  induction p generalizing Γ with
  | zero => exact holds_eq
  | read => exact holds_lookup t r z
  | neg p ih => rw [row, holds_neg, ih, jump]
  | both p q ih jh => rw [row, holds_and, ih, jh, jump]
  | pre f hf p ih => exact ih t r (.app (.prim hf) z)
  | ex p ih =>
    rw [row, holds_ex, jump, (embed_surjective C N).exists]
    apply exists_congr
    intro x
    rw [ih, val_pair, val_wk, val_wk, val_wk]
    rfl

theorem holds_ranked (b t : Term Γ R) :
    C.Holds e (ranked b t) ↔
      C.frame.Ranked (fun n => apply C (C.val e b) n = C.zero) (C.val e t) := by
  simp only [ranked, holds_and, Ranked]
  apply and_congr
  · rw [holds_all, (embed_surjective C N).forall]
    apply forall_congr'
    intro z
    rw [holds_iff, holds_lookup, holds_eq, val_app, val_wk, val_wk]
    rfl
  · rw [holds_all, (embed_surjective C N).forall₂]
    apply forall_congr'
    intro r
    rw [holds_all]
    apply forall_congr'
    intro z
    rw [holds_iff, holds_lookup, holds_row, val_succ, val_wk, val_wk]
    rfl

theorem holds_truth {e : Assignment C.tower []} : C.Holds e truth ↔ C.frame.Truth := by
  rw [truth, holds_all, Truth, (embed_surjective C R).forall]
  apply forall_congr'
  intro b
  rw [holds_ex, (embed_surjective C R).exists]
  apply exists_congr
  intro t
  exact holds_ranked _ _

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain
