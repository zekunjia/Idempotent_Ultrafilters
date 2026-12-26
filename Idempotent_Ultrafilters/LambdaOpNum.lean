module

public import Idempotent_Ultrafilters.LambdaOp
public import Idempotent_Ultrafilters.LambdaRankedBase
public import Idempotent_Ultrafilters.LambdaTemplate

/-! # Numerical closure of predicate operations and the jump translation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op

variable {indexed : Bool}

variable {C : Frame indexed} {Γ : Ctx}

theorem test_eval (p : Op C) (hu : C.Projects)
    {Y : Args C Γ → C.Num → Prop} (y : Numeric C (N::Γ) fun e => Y e.1 e.2)
    {z : Args C Γ → C.Num} (hz : Poly C Γ z) :
    Numeric C Γ fun e => p.eval (Y e) (z e) := by
  induction p generalizing Γ with
  | test P h => exact h.sub_one (P := P) hz
  | read => exact y.sub_last hz
  | neg _ ih => exact (ih y hz).neg
  | conj _ _ ih jh => exact (ih y hz).and (jh y hz)
  | ex p ih =>
    apply Numeric.ex hu (Γ := Γ) (fun e i => p.eval (Y e) (C.pair (z e) i))
    exact ih (Γ := N::Γ) (Y := fun e => Y e.1) y.wk_before (hz.wk.pair Poly.last)
  | pre f h _ ih =>
    obtain ⟨g,hg⟩ := Poly.to_function (f := f) h
    exact ih y ((Poly.read g hz).congr (fun e => hg (z e)))

def ofJump (C : Frame indexed) : Internal.Jump.Formula → Op C
  | .zero => .test (fun n => n = C.zero) (Numeric.zero Poly.last)
  | .read => .read
  | .neg p => .neg (ofJump C p)
  | .both p q => .conj (ofJump C p) (ofJump C q)
  | .ex p => .ex (ofJump C p)
  | .pre _ hf p => .pre (C.unary hf) (Poly.last.unary hf) (ofJump C p)

theorem eval_ofJump (C : Frame indexed) (p : Internal.Jump.Formula) (Y : C.Num → Prop) (z : C.Num) :
    (ofJump C p).eval Y z ↔ C.jump Y p z := by
  induction p generalizing z <;> simp_all only [ofJump,eval,Frame.jump]

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op
