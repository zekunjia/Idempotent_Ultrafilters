module

public import Idempotent_Ultrafilters.LambdaPrograms

/-! # Stage equations for program lengths and addresses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Block

open Internal.Truth (Expr)

variable {C : Frame}

theorem stages_len_zero (p q : Expr) :
    (stages p q).len (C := C) C.zero =
      (fixed q).len (C := C) C.zero := by
  have a := Frame.Computes.zero C (fun _ => C.zero)
  exact ((a.unary (stages p q).size_pr).eq
    (a.unary (fixed q).size_pr)).valid fun _ => rfl

theorem stages_loc_zero (p q : Expr) (l z : C.Num) :
    (stages p q).loc C.zero l z = (fixed q).loc C.zero l z := by
  have a := Frame.Computes.var C (Frame.args2 l z)
  have o := Frame.Computes.zero C (Frame.args2 l z)
  exact (((stages p q).computes o (a 0) (a 1)).eq
    ((fixed q).computes o (a 0) (a 1))).valid fun _ => rfl

theorem stages_len_succ (p q : Expr) (i : C.Num) :
    (stages p q).len (C.succ i) = ((stages p q).fill p).len i := by
  have a := Frame.Computes.var C (fun _ => i) 0
  exact ((a.succ.unary (stages p q).size_pr).eq
    (a.unary ((stages p q).fill p).size_pr)).valid fun _ => rfl

theorem stages_loc_succ (p q : Expr) (i l z : C.Num) :
    (stages p q).loc (C.succ i) l z = ((stages p q).fill p).loc i l z := by
  have a := Frame.Computes.var C (Frame.args3 i l z)
  exact (((stages p q).computes (a 0).succ (a 1) (a 2)).eq
    (((stages p q).fill p).computes (a 0) (a 1) (a 2))).valid fun _ => rfl

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Block
