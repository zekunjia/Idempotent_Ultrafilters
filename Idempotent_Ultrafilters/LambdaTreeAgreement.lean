module

public import Idempotent_Ultrafilters.LambdaUniformRank
public import Idempotent_Ultrafilters.LambdaOpRows
public import Idempotent_Ultrafilters.LambdaVarTreeEval
public import Idempotent_Ultrafilters.LambdaLeafTest

/-! # Agreement of the table and unrolled evaluations at standard heights -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.VarTree

open Chain Frame.VarTree

variable {C : Chain} {Γ : Ctx} {e : Assignment C.tower Γ} {u : Elem C F}

/-- Each standard row is fixed by the recurrence, even if the numerical
sort also contains nonstandard addresses and child indices. -/
theorem holds_evalAt (k : ℕ) (c x : Var Γ R) (z : Term Γ N)
    {Y : C.Num → C.Num → Prop} (hy : (op (C := C.frame) (C.val e (.var c))).Rows
      (fun w => leaves (C := C.frame) (C.val e (.var c)) w (C.val e (.var x))) Y) :
    C.Holds e (evalAt k c x z) ↔ Y (C.numeral k) (C.val e z) := by
  induction k generalizing Γ with
  | zero => exact (holds_leafAt c x z).trans (hy.1 _).symm
  | succ k ih =>
    have child (i : Thread C.tower N) :
        C.Holds (Assignment.cons i e) (evalAt k c.succ x.succ (FixedTree.nextAt z)) ↔
          Y (C.numeral k) (C.binary FixedTree.child_pr (C.val e z) (embed C i)) := by
      rw [ih (e := Assignment.cons i e) c.succ x.succ (FixedTree.nextAt z) hy,
        FixedTree.nextAt, val_app, val_app, val_wk]
      rfl
    rw [evalAt, holds_or, holds_and, holds_and, holds_neg, holds_eq, val_app, val_zero,
      holds_all, holds_ex, C.numeral_succ, hy.2, eval_op,
      (embed_surjective C N).exists, (embed_surjective C N).forall]
    exact or_congr (and_congr Iff.rfl (exists_congr child))
      (and_congr Iff.rfl (forall_congr' child))

theorem agreement (hu : C.Free u) (ht : C.frame.Truth) {h : Term Γ N} {k : ℕ}
    (hk : C.val e h = C.numeral k) (c x : Var Γ R) :
    C.Holds e (evaluate h c x) ↔ C.Holds e (evalAt k c x .zero) := by
  rw [holds_evaluate,hk]
  constructor
  · rintro ⟨t,rows,atRoot⟩
    exact (holds_evalAt k c x .zero (Y := C.frame.column t) rows).mpr atRoot
  · intro atRoot
    obtain ⟨t,rows⟩ := (op (C := C.frame) (C.val e (.var c))).table hu.frameFree.toProjects ht.iterations
      (A := fun w => leaves (C := C.frame) (C.val e (.var c)) w (C.val e (.var x)))
      (leaves_numeric hu.frameFree.toProjects _ _)
    exact ⟨t,rows,(holds_evalAt k c x .zero (Y := C.frame.column t) rows).mp atRoot⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.VarTree
