module

public import Idempotent_Ultrafilters.LambdaPrograms

/-!
# Operand addresses of substituted prefix programs

The trailing program and the assignment vary independently. In particular
the first operand of a conjunction retains the second operand in its tail.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Block

open Internal.Truth (Expr)
open Internal.Jump.Prefix

variable {C : Frame}

theorem sub_neg (b : Block) (p : Expr) (i l z : C.Num) :
    C.unary subAddr_pr ((b.fill p.neg).loc i l z) = (b.fill p).loc i l z := by
  have a := Frame.Computes.var C (Frame.args3 i l z)
  apply ((((b.fill p.neg).computes (a 0) (a 1) (a 2)).unary subAddr_pr).eq
    ((b.fill p).computes (a 0) (a 1) (a 2))).valid
  intro x
  simp only [subAddr, fill, Expr.subst, Expr.code, List.cons_append, body_addr, arg_addr]

theorem sub_conj (b : Block) (p q : Expr) (i l z : C.Num) :
    C.unary subAddr_pr ((b.fill (p.conj q)).loc i l z) =
      (b.fill p).loc i ((b.fill q).add i l) z := by
  have a := Frame.Computes.var C (Frame.args3 i l z)
  have tail := (a 0).binary (a 1) (b.fill q).put_pr
  apply ((((b.fill (p.conj q)).computes (a 0) (a 1) (a 2)).unary subAddr_pr).eq
    ((b.fill p).computes (a 0) tail (a 2))).valid
  intro x
  simp [subAddr, put, fill, Expr.subst, Expr.code, body_addr, arg_addr]

theorem next_conj (b : Block) (p q : Expr) (i l z : C.Num) :
    C.unary nextAddr_pr ((b.fill (p.conj q)).loc i l z) = (b.fill q).loc i l z := by
  have a := Frame.Computes.var C (Frame.args3 i l z)
  apply ((((b.fill (p.conj q)).computes (a 0) (a 1) (a 2)).unary nextAddr_pr).eq
    ((b.fill q).computes (a 0) (a 1) (a 2))).valid
  intro x
  simp [nextAddr, second, fill, Expr.subst, Expr.code, body_addr, arg_addr, span_eq]

theorem quant_ex (b : Block) (p : Expr) (i l z m : C.Num) :
    C.binary quantAddr_pr ((b.fill p.ex).loc i l z) m =
      (b.fill p).loc i l (C.pair z m) := by
  let y : ℕ → C.Num := fun j => if j = 3 then m else Frame.args3 i l z j
  have a := Frame.Computes.var C y
  apply ((((b.fill p.ex).computes (a 0) (a 1) (a 2)).binary (a 3) quantAddr_pr).eq
    ((b.fill p).computes (a 0) (a 1) ((a 2).binary (a 3) Primrec₂.natPair))).valid
  intro x
  simp only [quantAddr, fill, Expr.subst, Expr.code, List.cons_append, body_addr, arg_addr]

private theorem at_loc (b d : Block) (t : Internal.Truth.Term)
    (h : ∀ n, d.form n = .atArg t (b.form n)) (i l z : C.Num) :
    C.unary atAddr_pr (d.loc i l z) = b.loc i l (C.unary t.primrec z) := by
  have a := Frame.Computes.var C (Frame.args3 i l z)
  apply (((d.computes (a 0) (a 1) (a 2)).unary atAddr_pr).eq
    (b.computes (a 0) (a 1) ((a 2).unary t.primrec))).valid
  intro x
  simp only [h, atAddr, Expr.code, List.cons_append, body_addr, output, arg_addr,
    param_addr, value_eq]

theorem at_arg (b : Block) (t : Internal.Truth.Term) (p : Expr) (i l z : C.Num) :
    C.unary atAddr_pr ((b.fill (.atArg t p)).loc i l z) =
      (b.fill p).loc i l (C.unary t.primrec z) :=
  at_loc (b.fill p) (b.fill (.atArg t p)) t (fun _ => rfl) i l z

theorem at_prev (b : Block) (t : Internal.Truth.Term) (i l z : C.Num) :
    C.unary atAddr_pr ((b.fill (.prev t)).loc i l z) =
      b.loc i l (C.unary t.primrec z) :=
  at_loc b (b.fill (.prev t)) t (fun _ => rfl) i l z

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Block
