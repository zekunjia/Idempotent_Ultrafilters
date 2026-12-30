module

public import Idempotent_Ultrafilters.WeakBaireSigns
public import Idempotent_Ultrafilters.WeakGraphCore

/-! # A single numerical program for the three Baire tracks

The selector is a closed one-input program, not an extensional
identity transferred from the standard natural numbers.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

variable {C : Frame false} (d : Weak C)

def dispatch (p q r : PRCode 1) :=
  PRCode.choose.at3 PRCode.left (p.at1 PRCode.right)
    (PRCode.choose.at3 (PRCode.pred.at1 PRCode.left) (q.at1 PRCode.right) (r.at1 PRCode.right))

theorem dispatch_val (p q r : PRCode 1) (x : C.Num) :
    d.M.unary (dispatch p q r) x =
    d.M.branch (C.left x) (d.M.unary p (C.right x))
      (d.M.branch (d.M.previous (C.left x)) (d.M.unary q (C.right x))
        (d.M.unary r (C.right x))) := by
  unfold dispatch PRCode.Model.unary
  rw [d.M.run_at3,d.M.run_at1,d.M.run_at3,d.M.run_at1,d.M.run_at1,d.M.run_at1]
  unfold Frame.left Frame.right
  rw [d.implements.as_left d.core,d.implements.as_right d.core]
  rfl

theorem dispatch_eq (p q r : PRCode 1) (z : C.Num) :
    d.M.unary (dispatch p q r) (C.pair C.zero z) = d.M.unary p z ∧
    d.M.unary (dispatch p q r) (C.pair (C.numeral 1) z) = d.M.unary q z ∧
    d.M.unary (dispatch p q r) (C.pair (C.numeral 2) z) = d.M.unary r z := by
  simp only [dispatch_val,left_pair,right_pair,
    show C.numeral 1 = C.succ C.zero from rfl,
    show C.numeral 2 = C.succ (C.succ C.zero) from rfl,
    d.implements.succ,d.implements.zero,d.M.branch_zero,d.M.branch_succ,d.M.prev_succ,and_self]

def channel (p : PRCode 1) (T : C.Real) (k : ℕ) (i w : C.Num) :=
  C.read T (d.M.unary p (C.pair (C.numeral k) (C.pair i w))) = C.zero

theorem channel_numeric (p : PRCode 1) (T : C.Real) (k : ℕ) :
    Binary C (d.channel p T k) := by
  obtain ⟨b,hb⟩ := d.captured (PRCode.Model.Computed.id.unary p)
  unfold channel
  simp only [← hb]
  exact Numeric.zero (Poly.read T (Poly.read b
    ((Poly.const (C.numeral k)).pair (Poly.last.wk.pair Poly.last))))

def ThreeTrack (B : C.Real) (P N R : C.Num → C.Num → Prop) : Prop :=
  (∀ i, C.Up (P i)) ∧
  (∀ i, C.Up (N i)) ∧
  (∀ i, C.Up (R i)) ∧
  (∀ i, C.Dense fun w => P i w ∨ N i w) ∧
  (∀ i w, P i w → ¬ N i w) ∧
  (∀ i, C.Dense (R i)) ∧
  ∀ X, (∀ i, C.Hits X (R i)) → ∀ i,
    (C.Hits X (P i) ↔ asserts B i X) ∧
    (C.Hits X (N i) → ¬ asserts B i X)

def Represents (p : PRCode 1) (B T : C.Real) : Prop :=
  ThreeTrack B (d.channel p T 0) (d.channel p T 1) (d.channel p T 2)

theorem Represents.baire {d : Weak C} {p : PRCode 1} {B T : C.Real}
    (e : d.Represents p B T) : C.Baire (asserts B) true := by
  obtain ⟨a,b,l,h,k,r,t⟩ := e
  exact ⟨_,_,_,d.channel_numeric p T 0,d.channel_numeric p T 1,d.channel_numeric p T 2,
    a,b,l,h,fun _ => k,r,fun X _ m i => ⟨(t X m i).1.mp,(t X m i).2⟩⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
