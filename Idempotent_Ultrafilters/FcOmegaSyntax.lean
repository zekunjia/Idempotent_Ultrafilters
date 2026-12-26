module

public import Idempotent_Ultrafilters.FcSatSyntax
public import Idempotent_Ultrafilters.NumericalOmega

/-!
# The diagonal jump tower in the typed combinator calculus

The successor relation is the fixed verifier of finite signed query traces,
with its own program index as input. Both row numbers and addresses are
quantified in the object language.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Lambda.Henkin (Frame)

variable {Γ : Ctx}

def towerJump (b t : Term Γ R) : Form Γ :=
  let z : Term (N::Γ) N := .var .here
  let r : Term (N::N::Γ) N := .var (.there .here)
  let w : Term (N::N::Γ) N := .var .here
  .and (.all N ((lookup t.wk (.num 0) z).iff (isZero (b.wk.atNum z))))
    (.all N (.all N ((lookup t.wk.wk r.succ w).iff
      (row Internal.Jump.Verification.step t.wk.wk r w))))

def omegaJumps : Form [] :=
  .all R (.ex R (towerJump (.var (.there .here)) (.var .here)))

namespace Henkin.Chain

namespace Framed

variable {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
  {e : Assignment C.tower Γ} (d : C.Framed indexed)

theorem holds_row (p : Internal.Jump.Formula) (t : Term Γ R) (r z : Term Γ N) :
    C.Holds e (row p t r z) ↔ d.model.jump (d.model.column (C.val e t) (C.val e r)) p
      (C.val e z) := by
  induction p generalizing Γ with
  | zero => exact holds_isZero e z
  | read => exact d.holds_lookup t r z
  | neg p ih => rw [row,holds_neg,ih]; rfl
  | both p q ih jh => rw [row,holds_and,ih,jh]; rfl
  | pre f hf p ih => exact ih t r ((un f hf).atNum z)
  | ex p ih =>
    erw [row,holds_ex,Frame.jump,d.numbers.exists]
    apply exists_congr
    intro x
    rw [ih,d.val_pair,val_wk,val_wk,val_wk]
    rfl

theorem holds_towerJump (b t : Term Γ R) :
    C.Holds e (towerJump b t) ↔ d.model.TowerJump
      (fun n => d.model.read (C.val e b) n = d.model.zero) (C.val e t) := by
  erw [towerJump,holds_and,Frame.TowerJump]
  apply and_congr
  · rw [d.numbers.forall]
    simp only [holds_all,holds_iff,d.holds_lookup,holds_isZero,d.val_atNum,val_wk]
    rfl
  · rw [d.numbers.forall₂]
    simp only [holds_all,holds_iff,d.holds_lookup,d.holds_row,val_succ,val_wk]
    rfl

theorem holds_omegaJumps {e : Assignment C.tower []} :
    C.Holds e omegaJumps ↔ d.model.OmegaJumps := by
  rw [omegaJumps,holds_all,Frame.OmegaJumps,d.reals.forall]
  apply forall_congr'
  intro b
  rw [holds_ex,d.reals.exists]
  apply exists_congr
  intro t
  exact d.holds_towerJump _ _

end Framed

variable {C : Chain} {e : Assignment C.tower Γ}

theorem holds_row (p : Internal.Jump.Formula) (t : Term Γ R) (r z : Term Γ N) :
    C.Holds e (row p t r z) ↔ C.frame.jump (C.frame.column (C.val e t) (C.val e r)) p
      (C.val e z) :=
  C.indexedFrame.holds_row p t r z

theorem holds_towerJump (b t : Term Γ R) :
    C.Holds e (towerJump b t) ↔ C.frame.TowerJump
      (fun n => C.frame.read (C.val e b) n = C.frame.zero) (C.val e t) :=
  C.indexedFrame.holds_towerJump b t

theorem holds_omegaJumps {e : Assignment C.tower []} :
    C.Holds e omegaJumps ↔ C.frame.OmegaJumps :=
  C.indexedFrame.holds_omegaJumps

end Henkin.Chain

end Idempotent_Ultrafilters.Higher.Fc
