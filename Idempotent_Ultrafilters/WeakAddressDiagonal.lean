module

public import Idempotent_Ultrafilters.WeakAddressTree
public import Idempotent_Ultrafilters.WeakDiagonal

/-! # Triangular satisfaction and section addresses without indexed transfer -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

variable {C : Frame false} {d : Weak C}

variable (d : Weak C)

def triangular : Address d where
  pack := PRCode.diagPair
  fst := PRCode.diagLeft
  snd := PRCode.diagRight
  unpack := d.arith.diagUnpair_pair
  repack := d.arith.diagPair_left_right

theorem standard (i : ℕ) : C.numeral i = d.M.std i := by
  induction i with
  | zero => exact d.implements.zero
  | succ i ih => rw [C.numeral_succ,d.implements.succ,ih]; rfl

theorem triangular_pair (i j : ℕ) :
    d.triangular.pair (C.numeral i) (C.numeral j) = C.numeral (Triangular.pair i j) := by
  rw [d.standard,d.standard,d.standard]
  exact d.arith.diagPair_std i j

theorem triangular_truth : d.triangular.SatAll ↔ C.SatAll := d.triangular.truth

/-- A single pair of closed address programs suffices for every
condition on binary sections, including quantified conditions. -/
theorem triangular_sections (P : (C.Num → C.Num → C.Num) → Prop) :
    (∃ Y, C.Bits Y ∧ P (fun i j => C.read Y (d.M.diagPair i j))) ↔
      ∃ T, C.Bits T ∧ P (fun i j => C.read T (C.pair i j)) :=
  d.triangular.matrices P

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
