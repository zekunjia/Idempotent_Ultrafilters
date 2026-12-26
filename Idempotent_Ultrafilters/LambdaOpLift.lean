module

public import Idempotent_Ultrafilters.LambdaOpOpen
public import Idempotent_Ultrafilters.LambdaOpenAtoms

/-!
# Packing an open evaluation into one register

In a negation the new number replaces the word by a longer one, whereas
in an existential quantifier it extends the assignment and keeps the word.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op

variable {indexed : Bool}

variable {C : Frame indexed}

def lift : Op C → Op C
  | .test P h => .test (fun v => P (C.left v)) (Numeric.sub_one (P := P) h Poly.last.left)
  | .read => .read
  | .neg p => .neg (.ex (.conj
      (.test (fun v => C.Prefix (C.right (C.left v)) (C.right v))
        (Poly.last.left.right.prefix Poly.last.right))
      (.pre (fun v => C.pair (C.left (C.left v)) (C.right v))
        (Poly.last.left.left.pair Poly.last.right) p.lift)))
  | .conj p q => .conj p.lift q.lift
  | .ex p => .ex (.pre (fun v =>
      C.pair (C.pair (C.left (C.left v)) (C.right v)) (C.right (C.left v)))
      ((Poly.last.left.left.pair Poly.last.right).pair Poly.last.left.right) p.lift)
  | .pre f h p => .pre (fun v => C.pair (f (C.left v)) (C.right v))
      ((Poly.reindex (x := f) (y := C.left) h Poly.last.left).pair Poly.last.right) p.lift

theorem eval_lift (p : Op C) (Y : C.Num → Prop) (z w : C.Num) :
    p.lift.eval Y (C.pair z w) ↔ p.opened (fun i j => Y (C.pair i j)) z w := by
  induction p generalizing z w with
  | test => simp only [lift, eval, opened, Frame.left_pair]
  | read => rfl
  | neg p ih =>
    simp only [lift, eval, opened, Frame.left_pair, Frame.right_pair, ih, not_exists, not_and]
  | conj _ _ ih jh => exact and_congr (ih z w) (jh z w)
  | ex _ ih | pre _ _ _ ih =>
    simp only [lift, eval, opened, Frame.left_pair, Frame.right_pair, ih]

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op
