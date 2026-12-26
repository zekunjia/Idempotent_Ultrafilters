module

public import Idempotent_Ultrafilters.LambdaRegister

/-! # Operations on a unary predicate with internal tests and reindexing -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

inductive Op (C : Frame indexed) where
  | test (P : C.Num → Prop) (h : Numeric C [N] fun e => P e.2)
  | read
  | neg (p : Op C)
  | conj (p q : Op C)
  | ex (p : Op C)
  | pre (f : C.Num → C.Num) (h : Poly C [N] fun e => f e.2) (p : Op C)

variable {C : Frame indexed}

def Op.eval (Y : C.Num → Prop) : Op C → C.Num → Prop
  | .test P _, z => P z
  | .read, z => Y z
  | .neg p, z => ¬ p.eval Y z
  | .conj p q, z => p.eval Y z ∧ q.eval Y z
  | .ex p, z => ∃ m, p.eval Y (C.pair z m)
  | .pre f _ p, z => p.eval Y (f z)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
