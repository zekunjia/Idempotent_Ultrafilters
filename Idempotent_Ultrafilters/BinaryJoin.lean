module

public import Idempotent_Ultrafilters.WeakTreeQuery
public import Idempotent_Ultrafilters.SatJoin
public import Idempotent_Ultrafilters.FcInterleave

/-! # The binary even/odd join at all internal indices -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher

namespace Lambda.Henkin.Frame

def Joins (C : Frame false) (B X Y : C.Real) : Prop :=
  C.Bits Y ∧ ∀ n,
    (C.read Y (C.binary Primrec.nat_add n n) = C.zero ↔ C.read B n = C.zero) ∧
    (C.read Y (C.succ (C.binary Primrec.nat_add n n)) = C.zero ↔ C.read X n = C.zero)

theorem Weak.joins {C : Frame false} (d : Weak C) (k : d.V.QueryOps)
    {B X Y : C.Real} (b : C.Bits Y) (a : ∀ i, C.read Y i = C.zero ↔ C.mixed B X i) :
    C.Joins B X Y := by
  let _ : C.Odd := ⟨fun _ => d.implements.odd_test k d.arith⟩
  exact ⟨b,fun n => ⟨(a _).trans ((d.symbols k).even B X n),
    (a _).trans (C.mixed_odd B X n)⟩⟩

end Lambda.Henkin.Frame

namespace Lambda.Henkin.Chain.Framed

theorem joins {Γ : Ctx} {C : Chain .recursion} {e : Assignment C.tower Γ}
    (v : C.Framed false) (d : Frame.Weak v.model) (k : d.V.QueryOps) (B X : Term Γ R) :
    v.model.Joins (C.val e B) (C.val e X) (C.val e (interleave B X)) :=
  d.joins k (v.interleave_bits B X) (v.val_interleave B X)

end Lambda.Henkin.Chain.Framed

namespace Fc.Henkin.Chain.Framed

theorem joins {Γ : Ctx} {C : Chain .elementary} {e : Assignment C.tower Γ}
    (v : C.Framed false) (d : Lambda.Henkin.Frame.Weak v.model) (k : d.V.QueryOps)
    (B X : Term Γ R) :
    v.model.Joins (C.val e B) (C.val e X) (C.val e (interleave B X)) :=
  d.joins k (v.interleave_bits B X) (v.val_interleave B X)

end Fc.Henkin.Chain.Framed

end Idempotent_Ultrafilters.Higher
