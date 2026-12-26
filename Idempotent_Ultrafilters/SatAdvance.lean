module

public import Idempotent_Ultrafilters.SatAdvanceStep

/-! # Agreement with any compositional satisfaction set after enough updates -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {C : Frame indexed}

theorem update_agrees [C.DomainLaws] {A : C.Num → Prop} {Y : C.Num → C.Num → Prop} (hu : C.Projects)
    (rows : C.update.Rows (fun z => A (C.right z)) Y) (d : Binary C Y)
    {T : C.Real} (h : C.Clauses A T) (r p s : C.Num) (hr : C.LT p r) :
    Y r (C.cell p s) ↔ C.satAt T p s := by
  let P (i : C.Num) := ∀ q w, C.LT q i → (Y i (C.cell q w) ↔ C.satAt T q w)
  have test : Numeric C [N] (fun e => P e.2) := by
    unfold P
    apply Numeric.all hu
    apply Numeric.all hu
    have i : Poly C [N,N,N] (fun e => e.1.1.2) := Poly.last.wk.wk
    have q : Poly C [N,N,N] (fun e => e.1.2) := Poly.last.wk
    exact (q.lt i).imp ((d.on i (q.cell Poly.last)).iff
      (Numeric.column T q (q.trim Poly.last)))
  have step (i) (prev : P i) : P (C.succ i) := by
    intro q w lt
    exact (rows.2 i _).trans ((C.update_advance (Y i)).compare h.advance
      (rows_oracle rows d i) prev q w lt)
  exact Numeric.induct (P := P) test (fun q _ lt => (lt (C.zero_le q)).elim) step r p s hr

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
