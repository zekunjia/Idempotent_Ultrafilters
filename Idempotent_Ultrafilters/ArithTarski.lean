module

public import Idempotent_Ultrafilters.ArithBase
public import Idempotent_Ultrafilters.JumpPrefix

/-!
# Finite jumps and undefinability of a uniform truth table

Each individual formula with an arithmetic oracle defines an arithmetic
set. A single arithmetic table for all the formulas is impossible, even
with arbitrary entries allowed off the valid keys. The diagonal formula
uses an identically false replacement for its oracle, so this obstruction
works for any proposed base predicate.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Arith

open Encodable Internal

variable {B : Truth.Rel}

theorem A.eval (h : A B) (p : Jump.Formula) : A (p.eval B) := by
  obtain ⟨q,hq⟩ := h
  have eq : q.eval (fun _ => False) = B := funext fun n => propext (hq n).symm
  refine ⟨p.subst q,fun n => ?_⟩
  rw [Jump.Formula.subst_eval,eq]
  rfl

theorem A.jump (h : A B) : A (Jump.jump B) :=
  (h.eval Jump.Verification.step).congr fun n => (Jump.Verification.step_eval B n).symm

theorem A.finite_jumps (h : A B) (n : ℕ) : A (Jump.jump^[n] B) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.jump

private def diagonalKey (n : ℕ) : ℕ × ℕ × ℕ :=
  (n.unpair.1,n.unpair.2,n)

private theorem diagonalKey_prim : Primrec diagonalKey :=
  (Primrec.fst.comp Primrec.unpair).pair ((Primrec.snd.comp Primrec.unpair).pair Primrec.id)

theorem not_sat {T : Jump.Table} (ht : A T) : ¬ Jump.Sat B T := by
  intro hs
  obtain ⟨q,hq⟩ := ht
  let never : Jump.Formula := .both .zero (.neg .zero)
  have off : never.eval B = (fun _ => False) := by
    funext n
    simp [never,Jump.Formula.eval]
  let p : Jump.Formula :=
    .neg (.pre (fun n => encode (diagonalKey n)) (Primrec.encode.comp diagonalKey_prim)
      (q.subst never))
  let n := Nat.pair p.rank p.code
  have key : diagonalKey n = p.key n := by
    simp [diagonalKey,n,Jump.Formula.key]
  have diag : p.eval B n ↔ ¬ T (diagonalKey n) := by
    change (¬ (q.subst never).eval B (encode (diagonalKey n))) ↔ _
    rw [Jump.Formula.subst_eval,off]
    exact not_congr (hq _).symm
  rw [key] at diag
  exact iff_not_self ((Jump.sat_iff.mp hs p n).trans diag)

end Idempotent_Ultrafilters.Higher.Arith
