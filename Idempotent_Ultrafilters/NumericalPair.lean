module

public import Idempotent_Ultrafilters.LambdaPredTransferOps

/-! # Decoding and normalization without projections -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable (C : Frame indexed)

def pair (i j : C.Num) := C.binary Primrec₂.natPair i j
def left (i : C.Num) := C.unary (Primrec.fst.comp Primrec.unpair) i
def right (i : C.Num) := C.unary (Primrec.snd.comp Primrec.unpair) i

@[simp] theorem left_pair (i j : C.Num) : C.left (C.pair i j) = i := by
  cases indexed with
  | false => exact (C.localRules rfl).left i j C.zero C.zero
  | true =>
    have a := Computes.var C (args2 i j) 0
    have b := Computes.var C (args2 i j) 1
    exact (((a.binary b Primrec₂.natPair).unary (Primrec.fst.comp Primrec.unpair)).eq a).valid
      fun x => congrArg Prod.fst (Nat.unpair_pair (x 0) (x 1))

@[simp] theorem right_pair (i j : C.Num) : C.right (C.pair i j) = j := by
  cases indexed with
  | false => exact (C.localRules rfl).right i j C.zero C.zero
  | true =>
    have a := Computes.var C (args2 i j) 0
    have b := Computes.var C (args2 i j) 1
    exact (((a.binary b Primrec₂.natPair).unary (Primrec.snd.comp Primrec.unpair)).eq b).valid
      fun x => congrArg Prod.snd (Nat.unpair_pair (x 0) (x 1))

theorem sign_positive (x : C.Num) (h : x ≠ C.zero) :
    C.unary (Primrec.nat_min.comp Primrec.id (Primrec.const 1)) x = C.succ C.zero := by
  cases indexed with
  | false => exact (C.localRules rfl).minYes x C.zero C.zero C.zero h
  | true =>
    rw [C.binary_comp Primrec.nat_min Primrec.id (Primrec.const 1),C.unary_id,C.unary_const]
    exact C.positive _ h

theorem bar_bound (x : C.Num) :
    C.binary Primrec.nat_sub
      (C.unary (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id) x) (C.succ C.zero) = C.zero := by
  cases indexed with
  | false => exact (C.localRules rfl).barBound x C.zero C.zero C.zero
  | true =>
    have b := Computes.var C (fun _ => x) 0
    exact ((b.unary (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)).le
      (Computes.zero C _).succ).valid fun z => show 1 - z 0 ≤ 1 from Nat.sub_le _ _

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
