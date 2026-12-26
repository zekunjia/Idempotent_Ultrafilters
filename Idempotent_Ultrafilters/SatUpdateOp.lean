module

public import Idempotent_Ultrafilters.SatUpdateBase

/-! # Simultaneous compositional update of all formula registers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

open scoped Classical

namespace Op

variable {C : Frame indexed}

def branch (P : C.Num → Prop) (a : Numeric C [N] fun e => P e.2) (p q : Op C) : Op C :=
  let t := Op.test P a
  .neg (.conj (.neg (.conj t p)) (.neg (.conj (.neg t) q)))

theorem eval_branch (P : C.Num → Prop) (a : Numeric C [N] fun e => P e.2)
    (p q : Op C) (Y : C.Num → Prop) (z : C.Num) :
    (branch P a p q).eval Y z ↔ if P z then p.eval Y z else q.eval Y z := by
  by_cases h : P z <;> simp [branch,eval,h]

end Op


variable (C : Frame indexed)

/-- An oracle address is copied. All other addresses hold a formula
and an assignment. Unused formula tags denote predicate applications. -/
def update : Op C :=
  let arg (z : C.Num) := C.right (C.left (C.right z))
  let s (z : C.Num) := C.right (C.right z)
  let l (z : C.Num) := C.tv (s z) (C.left (arg z))
  let r (z : C.Num) := C.tv (s z) (C.right (arg z))
  let onTag (k : ℕ) := Op.branch (C := C)
    (fun z => C.left (C.left (C.right z)) = C.numeral k)
    (Numeric.eq Poly.last.right.left.left (.const (C.numeral k)))
  have a : Poly C [N] fun e => arg e.2 := Poly.last.right.left.right
  have b : Poly C [N] fun e => s e.2 := Poly.last.right.right
  Op.branch (fun z => C.left z = C.zero) (Numeric.zero Poly.last.left) .read <|
  onTag 0 (.test (fun z => l z = r z) (Numeric.eq (b.tv a.left) (b.tv a.right))) <|
  onTag 1 (.test (fun z => C.LT (l z) (r z)) ((b.tv a.left).lt (b.tv a.right))) <|
  onTag 3 (.neg (.pre (fun z => C.cell (arg z) (s z)) (a.cell b) .read)) <|
  onTag 4 (.conj (.pre (fun z => C.cell (C.left (arg z)) (s z)) (a.left.cell b) .read)
    (.pre (fun z => C.cell (C.right (arg z)) (s z)) (a.right.cell b) .read)) <|
  onTag 5 (.ex (.pre (fun z => C.cell (C.right (arg (C.left z)))
    (C.put (s (C.left z)) (C.left (arg (C.left z))) (C.right z)))
    (Poly.last.left.right.left.right.right.cell
      (Poly.last.left.right.right.put Poly.last.left.right.left.right.left Poly.last.right))
    .read)) <|
  .pre (fun z => C.oracle (C.tv (s z) (arg z))) (b.tv a).oracle .read

theorem update_oracle (Y : C.Num → Prop) (n : C.Num) :
    C.update.eval Y (C.oracle n) ↔ Y (C.oracle n) := by
  rw [update,Op.eval_branch,oracle,left_pair,ite_eq_left rfl,Op.eval]

theorem update_cell (Y : C.Num → Prop) (k t s : C.Num) :
    C.update.eval Y (C.cell (C.pair k t) s) ↔
      let a := C.trim (C.pair k t) s
      if k = C.numeral 0 then C.tv a (C.left t) = C.tv a (C.right t)
      else if k = C.numeral 1 then C.LT (C.tv a (C.left t)) (C.tv a (C.right t))
      else if k = C.numeral 3 then ¬ Y (C.cell t a)
      else if k = C.numeral 4 then Y (C.cell (C.left t) a) ∧ Y (C.cell (C.right t) a)
      else if k = C.numeral 5 then ∃ m, Y (C.cell (C.right t) (C.put a (C.left t) m))
      else Y (C.oracle (C.tv a t)) := by
  have one : C.numeral 1 ≠ C.zero := C.succ_ne_zero C.zero
  simp only [update, Op.eval_branch, Op.eval, cell, left_pair, right_pair, one, ite_false]

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
