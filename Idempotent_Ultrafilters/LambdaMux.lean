module

public import Idempotent_Ultrafilters.LambdaMuxBase
public import Idempotent_Ultrafilters.LambdaRankedBase

/-! # Decoding a prefix evaluation step in a deciding chain

Every primitive recursive test is transferred as a zero test. All branch
identities hold at internal addresses, including assignments and tapes not
given by standard numerals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

open Internal.Jump Internal.Jump.Prefix
open scoped Classical

variable (C : Frame) (Y : C.Num → Prop) (z : C.Num)

theorem jump_test {P : ℕ → Prop} [DecidablePred P] (hp : PrimrecPred P) {Q : Prop}
    (h : C.Preserves (fun _ => z) (fun a => P (a 0)) Q) :
    C.jump Y (.test P hp) z ↔ Q := by
  have f : Primrec (fun n => if P n then (0 : ℕ) else 1) :=
    Primrec.ite hp (Primrec.const 0) (Primrec.const 1)
  have r := ((Computes.var C (fun _ => z) 0).unary f).eq (Computes.zero C _)
  exact (r.iff h).valid fun a => by simp

theorem jump_mux (k : ℕ) (p q : Formula) : C.jump Y (mux k p q) z ↔
    if C.unary tag_pr z = C.numeral k then C.jump Y p z else C.jump Y q z := by
  have e := C.jump_test Y z (Primrec.eq.comp tag_pr (Primrec.const k))
    (((Computes.var C (fun _ => z) 0).unary tag_pr).eq (Computes.num C _ k))
  unfold mux
  change (¬ (_ ∧ ¬ C.jump Y p z) ∧ ¬ (¬ _ ∧ ¬ C.jump Y q z)) ↔ _
  rw [e]
  split <;> tauto

theorem jump_flipped : C.jump Y flipped z ↔
    (Y (C.unary probeAddr_pr z) ↔ C.left (C.unary output_pr z) = C.zero) := by
  have e := C.jump_test Y z
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp output_pr)) (Primrec.const 0))
    ((((Computes.var C (fun _ => z) 0).unary output_pr).unary
      (Primrec.fst.comp Primrec.unpair)).eq (Computes.zero C _))
  rw [left,← e]
  unfold flipped Formula.iff'
  simp only [jump]
  change (¬ (Y (C.unary probeAddr_pr z) ∧ ¬ _) ∧ ¬ (_ ∧ ¬ Y (C.unary probeAddr_pr z))) ↔ _
  tauto

theorem jump_quantified : C.jump Y quantified z ↔
    ∃ m, Y (C.binary quantAddr_pr z m) := by
  refine exists_congr fun m => iff_of_eq (congrArg Y ?_)
  have i := Computes.var C (args2 z m) 0
  have j := Computes.var C (args2 z m) 1
  have p := i.binary j Primrec₂.natPair
  have k : Primrec (fun w : ℕ => quantAddr w.unpair.1 w.unpair.2) :=
    quantAddr_pr.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  exact ((p.unary k).eq (i.binary j quantAddr_pr)).valid fun a => by
    simp only [Nat.unpair_pair]

theorem jump_step : C.jump Y step z ↔ C.Branch Y z := by
  have i := Computes.var C (fun _ => z) 0
  have s := i.unary s_pr
  have t := i.unary t_pr
  have eq := C.jump_test Y z (Primrec.eq.comp s_pr t_pr) (s.eq t)
  have lt := C.jump_test Y z (Primrec.nat_lt.comp s_pr t_pr) (s.lt t)
  simp only [step,jump_mux,eq,lt,jump_flipped,jump_quantified,Branch]
  rfl

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
