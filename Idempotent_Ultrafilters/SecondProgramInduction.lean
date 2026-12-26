module

public import Idempotent_Ultrafilters.SecondProgramAxioms
public import Idempotent_Ultrafilters.FcProgramAlphabet

/-! # Program equations and numerical induction in the two-sorted semantics -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Programs

open PRCode (Vocabulary)
open Fc.Programs (Valid)
variable {V : Vocabulary} {n : ℕ} {S : System}

private theorem packed {x : Fin n → S.Num → S.Num}
    (a : ∀ i, S.Expr (fun j _ => x i j)) :
    S.Expr (fun j _ => pack S.zero S.pair (fun i => x i j)) := by
  induction n with
  | zero => exact .param _
  | succ k ih =>
    exact .binary Primrec₂.natPair (a 0) (ih (x := Fin.tail x) fun i => a i.succ)

variable {R : Vocabulary} {U : Fc.Programs.Ops S.Num} (d : Valid V ((ops R S).rewire U))

private theorem computed {f : S.Num → S.Num} (a : d.model.Computed f) :
    S.Expr (fun i _ => f i) := by
  induction a with
  | id => exact .first
  | const x => exact .param x
  | apply p _ ih => exact .binary (primitive R p) (.param _) (packed ih)

theorem matrix_rewire {P : S.Num → Prop} (a : d.model.Test P) :
    S.Matrix (fun i _ => P i) := by
  induction a with
  | eq a b => exact .eq (computed d a) (computed d b)
  | bot =>
    have m := System.Matrix.neg (S := S) (.eq (.param S.zero) (.param S.zero))
    simpa only [not_true_eq_false] using m
  | @imp p q _ _ ih jh =>
    have e : (fun i (_ : S.Num) => p i → q i) = (fun i _ => ¬p i ∨ q i) :=
      funext fun _ => funext fun _ => propext imp_iff_not_or
    rw [e]
    exact .either ih.neg jh
  | and _ _ ih jh => exact .both ih jh

theorem arithmetic_rewire (s : S.Base) : d.model.Arithmetic where
  nonzero := s.nonzero
  injective := fun a b e =>
    (d.model.prev_succ a).symm.trans ((congrArg d.model.previous e).trans (d.model.prev_succ b))
  induct a := s.induce (matrix_rewire d a)

theorem matrix (d : Valid V (ops V S)) {P : S.Num → Prop} (a : d.model.Test P) :
    S.Matrix (fun i _ => P i) :=
  matrix_rewire (R := V) (U := ops V S) d a

theorem arithmetic (d : Valid V (ops V S)) (s : S.Base) : d.model.Arithmetic :=
  arithmetic_rewire (R := V) (U := ops V S) d s

end Idempotent_Ultrafilters.Higher.Second.Programs
