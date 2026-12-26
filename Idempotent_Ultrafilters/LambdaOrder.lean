module

public import Idempotent_Ultrafilters.LambdaPredTransferOps
public import Idempotent_Ultrafilters.LambdaNumericLogic

/-! # Internal order and successor comparisons -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable (C : Frame indexed)

def LE (x y : C.Num) : Prop := C.binary Primrec.nat_sub x y = C.zero
def LT (x y : C.Num) : Prop := C.binary Primrec.nat_sub y x ≠ C.zero

theorem le_total (x y : C.Num) : C.LE x y ∨ C.LE y x := by
  cases indexed with
  | false => exact (C.localRules rfl).order x y C.zero C.zero
  | true =>
    have a := Computes.var C (args2 x y) 0
    have b := Computes.var C (args2 x y) 1
    exact ((a.le b).or (b.le a)).valid (fun _ => Nat.le_total _ _)

theorem zero_le (x : C.Num) : C.LE C.zero x := by
  cases indexed with
  | false => exact (C.localRules rfl).least x C.zero C.zero C.zero
  | true =>
    exact ((Computes.zero C (fun _ => x)).le (Computes.var C (fun _ => x) 0)).valid
      fun _ => Nat.zero_le _

theorem lt_succ (x : C.Num) : C.LT x (C.succ x) := by
  cases indexed with
  | false => exact (C.localRules rfl).ltSucc x C.zero C.zero C.zero
  | true =>
    have a := Computes.var C (fun _ => x) 0
    exact (a.lt a.succ).valid fun _ => Nat.lt_succ_self _

theorem succ_le (x y : C.Num) : C.LE (C.succ x) y ↔ C.LT x y := by
  cases indexed with
  | false => exact (C.localRules rfl).succLe x y C.zero C.zero
  | true =>
    have a := Computes.var C (args2 x y) 0
    have b := Computes.var C (args2 x y) 1
    exact ((a.succ.le b).iff (a.lt b)).valid fun _ => Iff.rfl

theorem le_succ_split (x y : C.Num) : C.LE x (C.succ y) → C.LE x y ∨ x = C.succ y := by
  cases indexed with
  | false => exact (C.localRules rfl).split x y C.zero C.zero
  | true =>
    have a := Computes.var C (args2 x y) 0
    have b := Computes.var C (args2 x y) 1
    exact ((a.le b.succ).imp ((a.le b).or (a.eq b.succ))).valid fun _ => by omega

variable {C} {x y z : C.Num}

theorem LE.refl (x : C.Num) : C.LE x x := (C.eq_zero x x).mpr rfl |>.1

theorem LE.antisymm (a : C.LE x y) (b : C.LE y x) : x = y := (C.eq_zero x y).mp ⟨a,b⟩

theorem LE.trans (a : C.LE x y) (b : C.LE y z) : C.LE x z := by
  cases indexed with
  | false => exact (C.localRules rfl).trans x y z C.zero a b
  | true =>
    have i := Computes.var C (args3 x y z) 0
    have j := Computes.var C (args3 x y z) 1
    have k := Computes.var C (args3 x y z) 2
    exact ((i.le j).imp ((j.le k).imp (i.le k))).valid (fun _ => Nat.le_trans) a b

theorem LT.le (a : C.LT x y) : C.LE x y := (C.le_total x y).resolve_right a

theorem LT.of_le (a : C.LT x y) (b : C.LE y z) : C.LT x z := fun d => a (b.trans d)

theorem LT.of_ge (a : C.LT y z) (b : C.LE x y) : C.LT x z := fun d => a (LE.trans d b)

theorem LE.zero (a : C.LE x C.zero) : x = C.zero := a.antisymm (C.zero_le _)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
