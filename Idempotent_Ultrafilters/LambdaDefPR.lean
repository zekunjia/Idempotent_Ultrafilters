module

public import Idempotent_Ultrafilters.LambdaRecRun
public import Idempotent_Ultrafilters.LambdaJumpExpr

/-! # Definability of each primitive recursive graph in the elementary language -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {C : Frame}

theorem DefFn.congr {f g : C.Num → C.Num} (h : C.DefFn f) (e : ∀ z, f z = g z) :
    C.DefFn g := _root_.funext e ▸ h

theorem DefFn.nat (C : Frame) {f : ℕ → ℕ} (h : Nat.Primrec f) :
    C.DefFn (C.unary (Primrec.nat_iff.mpr h)) := by
  induction h with
  | zero => exact (DefFn.zero C).congr fun z => (C.unary_const 0 z).symm
  | succ => exact (DefFn.succ C).congr fun z => (C.unary_succ z).symm
  | left => exact DefFn.left C
  | right => exact DefFn.right C
  | pair hf hg ih jh =>
    exact (ih.pair jh).congr fun z =>
      (C.binary_comp Primrec₂.natPair (Primrec.nat_iff.mpr hf) (Primrec.nat_iff.mpr hg) z).symm
  | comp hf hg ih jh =>
    exact (ih.comp jh).congr fun z =>
      (C.unary_comp (Primrec.nat_iff.mpr hf) (Primrec.nat_iff.mpr hg) z).symm
  | prec hf hg ih jh =>
    have d := Primrec₂.unpaired'.mp (Nat.Primrec.prec hf hg)
    have t := ih.recursion jh d
    have a (z : C.Num) := Computes.var C (fun _ => z) 0
    have b (z : C.Num) := Computes.zero C (fun _ => z)
    refine (t ?_ ?_).congr ?_
    · intro z
      exact (((a z).binary (b z) d).eq ((a z).unary (Primrec.nat_iff.mpr hf))).valid fun _ => rfl
    · intro z i
      have x := Computes.var C (args2 z i) 0
      have y := Computes.var C (args2 z i) 1
      have p := x.binary (y.binary (x.binary y d) Primrec₂.natPair) Primrec₂.natPair
      exact ((x.binary y.succ d).eq (p.unary (Primrec.nat_iff.mpr hg))).valid fun _ => rfl
    · intro z
      exact C.binary_comp d (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp Primrec.unpair) z |>.symm

theorem DefFn.primrec (C : Frame) {f : ℕ → ℕ} (h : Primrec f) : C.DefFn (C.unary h) :=
  DefFn.nat C (Primrec.nat_iff.mp h)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
