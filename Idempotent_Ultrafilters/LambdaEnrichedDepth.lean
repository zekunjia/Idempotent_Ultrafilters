module

public import Idempotent_Ultrafilters.SatLaws
public import Idempotent_Ultrafilters.LambdaVarTree

/-! # Address depth for the tree with root zero -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.VarTree

variable {indexed : Bool}

def depth : ℕ → ℕ
  | 0 => 0
  | n+1 => depth n.unpair.1 + 1
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_left_le _)

@[simp] theorem depth_child (t i : ℕ) : depth (FixedTree.child t i) = depth t + 1 := by
  rw [FixedTree.child, depth, Nat.unpair_pair]

theorem depth_address (t : ℕ) (p : List ℕ) :
    depth (p.foldl FixedTree.child t) = depth t + p.length := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    rw [List.foldl_cons, ih, depth_child, List.length_cons]
    omega

theorem depth_pr : Primrec depth := by
  let step (l : List ℕ) :=
    if l.length = 0 then 0 else l.getI (l.length - 1).unpair.1 + 1
  have hstep : Primrec step :=
    Primrec.ite (Primrec.eq.comp Primrec.list_length (Primrec.const 0)) (Primrec.const 0)
      (Primrec.succ.comp (Primrec.list_getI.comp Primrec.id
        (Primrec.fst.comp (Primrec.unpair.comp
          (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))))))
  have d : Primrec₂ (fun _ : ℕ => depth) := by
    apply Primrec.nat_strong_rec _ (g := fun _ l => some (step l))
      (Primrec.option_some.comp (hstep.comp Primrec.snd)).to₂
    intro _ n
    cases n with
    | zero => simp [step, depth]
    | succ n =>
      simp only [step, List.length_map, List.length_range, Nat.succ_ne_zero, ite_false,
        Nat.succ_sub_one]
      have lt : n.unpair.1 < n.succ := Nat.lt_succ_of_le (Nat.unpair_left_le _)
      rw [List.getI_eq_getElem _ (by simpa using lt), List.getElem_map, List.getElem_range,
        depth]
  exact d.comp (Primrec.const 0) Primrec.id

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.VarTree

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

namespace Tables

open Frame.RelFormula

def level := Pure.prim Frame.VarTree.depth_pr

def rootLevelTest : FiniteTest := eq (level O) O
def childLevelTest : FiniteTest := eq (level (.bin FixedTree.child_pr x y)) (s (level x))
def addZeroTest : FiniteTest := eq (add x O) x
def zeroAddTest : FiniteTest := eq (add O x) x
def remainingTest : FiniteTest := imp (eq (add x y) z) (eq (sub z x) y)
def belowTest : FiniteTest := imp (eq (add x (s y)) z) (lt x z)
def shiftTest : FiniteTest := imp (eq (add x (s y)) z) (eq (add (s x) y) z)
def lowerTest : FiniteTest := imp (lt x y) (eq (add x (s (sub y (s x)))) y)

structure Tree (C : Carrier) : Prop where
  rootLevel : FiniteTest.Valid C rootLevelTest
  childLevel : FiniteTest.Valid C childLevelTest
  addZero : FiniteTest.Valid C addZeroTest
  zeroAdd : FiniteTest.Valid C zeroAddTest
  remaining : FiniteTest.Valid C remainingTest
  below : FiniteTest.Valid C belowTest
  shift : FiniteTest.Valid C shiftTest
  lower : FiniteTest.Valid C lowerTest

end Tables

namespace Frame.VarTree

variable {indexed : Bool}

class Laws (C : Frame indexed) : Prop where
  rules : indexed = false → Tables.Tree C.toCarrier

instance (C : Frame) : Laws C where
  rules := by simp

theorem treeRules (C : Frame false) [h : Laws C] : Tables.Tree C.toCarrier := h.rules rfl

variable {C : Frame indexed} [Laws C]

def level (C : Frame indexed) (z : C.Num) := C.unary depth_pr z

theorem level_root (C : Frame indexed) [Laws C] : level C C.zero = C.zero := by
  cases indexed with
  | false => exact (treeRules C).rootLevel C.zero C.zero C.zero C.zero
  | true =>
    have d := C.unary_numeral depth_pr 0
    rw [depth] at d
    exact d

theorem level_child (z i : C.Num) :
    level C (C.binary FixedTree.child_pr z i) = C.succ (level C z) := by
  cases indexed with
  | false => exact (treeRules C).childLevel z i C.zero C.zero
  | true =>
    have a := Frame.Computes.var C (Frame.args2 z i)
    exact ((((a 0).binary (a 1) FixedTree.child_pr).unary depth_pr).eq
      ((a 0).unary depth_pr).succ).valid fun _ => depth_child _ _

end Frame.VarTree

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
