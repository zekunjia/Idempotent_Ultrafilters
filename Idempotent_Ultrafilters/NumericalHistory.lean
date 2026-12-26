module

public import Idempotent_Ultrafilters.NumericalZeros
public import Idempotent_Ultrafilters.SatClip

/-! # Finite histories for numerical recursion

The contents of a history at indices other than the one being updated are
preserved, even for indices not represented by standard numerals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

namespace Frame

variable {indexed : Bool}

variable (C : Frame indexed)

def historyAt (s i : C.Num) := C.binary History.entry_pr s i

def historyPut (s i m : C.Num) :=
  C.binary History.put_pr s (C.binary Primrec₂.natPair i m)

@[simp] theorem historyAt_put (s i m : C.Num) : C.historyAt (C.historyPut s i m) i = m := by
  cases indexed with
  | false => exact (C.localRules rfl).histEq s i m C.zero
  | true =>
    refine C.arith (.bin History.entry_pr
      (.bin History.put_pr (.var 0) (.pair (.var 1) (.var 2))) (.var 1))
      (.var 2) ?_ (args3 s i m)
    intro x
    change History.entry (History.put (x 0) (Nat.pair (x 1) (x 2))) (x 1) = x 2
    simp [History.entry, History.put, Internal.SatLang.read_write]

theorem historyAt_put_ne (s i m j : C.Num) (h : j ≠ i) :
    C.historyAt (C.historyPut s i m) j = C.historyAt s j := by
  cases indexed with
  | false => exact (C.localRules rfl).histNe s i m j h
  | true =>
    let d := Pure.bin Primrec.nat_max (.bin Primrec.nat_sub (.var 3) (.var 1))
      (.bin Primrec.nat_sub (.var 1) (.var 3))
    let a := fun k : ℕ => if k = 3 then j else args3 s i m k
    have hd : C.calc a d ≠ C.zero := fun e =>
      h ((C.eq_zero j i).mp ((C.max_zero _ _).mp e))
    refine C.arith_if_nonzero d (.bin History.entry_pr
      (.bin History.put_pr (.var 0) (.pair (.var 1) (.var 2))) (.var 3))
      (.bin History.entry_pr (.var 0) (.var 3)) ?_ a hd
    intro x hx
    change max (x 3 - x 1) (x 1 - x 3) ≠ 0 at hx
    have ne : x 3 ≠ x 1 := by omega
    change History.entry (History.put (x 0) (Nat.pair (x 1) (x 2))) (x 3) =
      History.entry (x 0) (x 3)
    simp [History.entry, History.put, Internal.SatLang.read_write, ne]

end Frame

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
