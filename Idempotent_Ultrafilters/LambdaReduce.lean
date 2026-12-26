module

public import Idempotent_Ultrafilters.LambdaPrograms
public import Idempotent_Ultrafilters.LambdaOrder
public import Idempotent_Ultrafilters.LambdaRankedBase

/-! # Reading a prefix below a rank bound -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Block

open Internal.Truth (Program Expr)
open Internal.Jump.Prefix Encodable Denumerable

variable {C : Frame}

theorem reduce (b : Block) (i s : C.Num) (hs : C.LE (b.len i) s) :
    ∃ r, s = C.succ r ∧ ∀ d : Block, (∀ n, d.size n < b.size n) → C.LE (d.len i) r := by
  have a := Frame.Computes.var C (Frame.args2 i s) 0
  have t := Frame.Computes.var C (Frame.args2 i s) 1
  have e := (a.unary b.size_pr).le t
  refine ⟨C.unary Primrec.pred s, ?_, ?_⟩
  · refine (e.imp (t.eq (t.unary Primrec.pred).succ)).valid ?_ hs
    intro x h
    have hpos : 0 < b.size (x 0) := by
      unfold size
      cases b.form (x 0) <;> simp [Expr.code]
    exact (Nat.succ_pred_eq_of_pos (hpos.trans_le h)).symm
  · intro d lt
    refine (e.imp ((a.unary d.size_pr).le (t.unary Primrec.pred))).valid ?_ hs
    intro x h
    exact Nat.le_pred_of_lt ((lt _).trans_le h)

def StableAt (b : Block) (t : C.Real) (i : C.Num) (Y : C.Num → Prop) : Prop :=
  ∀ s, C.LE (b.len i) s → ∀ l z, C.column t s (b.loc i l z) ↔ Y z

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Block
