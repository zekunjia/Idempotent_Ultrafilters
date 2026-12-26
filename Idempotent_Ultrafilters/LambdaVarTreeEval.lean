module

public import Idempotent_Ultrafilters.LambdaVarTree
public import Idempotent_Ultrafilters.LambdaRanked

/-!
# Tree evaluation by a variable-height table

The table is an object of type one, with a row for each internal stage.
The last conjunct reads the entry at the root and the requested height.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.VarTree

open Chain Frame.VarTree
open FixedTree (wordAt leafAt nextAt)

variable {C : Chain} {Γ : Ctx} {e : Assignment C.tower Γ}

def nodeAt (c t : Term Γ R) (r z : Term Γ N) : Form Γ :=
  let b := Form.eq (.app c z) .zero
  let p := lookup t.wk r.wk (nextAt z)
  (b.and (.ex N p)).or (b.neg.and (.all N p))

def table (c x : Var Γ R) (t : Term Γ R) : Form Γ :=
  let z : Term (N::Γ) N := .var .zero
  let r : Term (N::N::Γ) N := .var (.succ .zero)
  let w : Term (N::N::Γ) N := .var .zero
  .and (.all N ((lookup t.wk .zero z).iff (leafAt x.succ (.app (.var c.succ) z))))
    (.all N (.all N ((lookup t.wk.wk r.succ w).iff
      (nodeAt (.var c.succ.succ) t.wk.wk r w))))

def evaluate (h : Term Γ N) (c x : Var Γ R) : Form Γ :=
  .ex R (.and (table c.succ x.succ (.var .zero)) (lookup (.var .zero) h.wk .zero))

section

variable {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
  {e : Assignment C.tower Γ} (d : C.Framed indexed)

theorem holds_wordAt_in (x : Var Γ R) (s : Term Γ N) :
    C.Holds e (wordAt x s) ↔ d.model.Along (C.val e s) (C.val e (.var x)) := by
  rw [wordAt, holds_all, Frame.Along, (embed_surjective C N).forall]
  apply forall_congr'
  intro i
  rw [holds_imp, greater, holds_neg, holds_eq, holds_eq]
  change (d.model.LT (embed C i) (d.model.len (C.val (Assignment.cons i e) s.wk)) →
    apply C (C.val e (.var x)) (embed C i) =
      d.model.bit (C.val (Assignment.cons i e) s.wk) (embed C i)) ↔ _
  rw [val_wk]

theorem holds_leafAt_in (c x : Var Γ R) (z : Term Γ N) :
    C.Holds e (leafAt x (.app (.var c) z)) ↔
      leaves (C := d.model) (C.val e (.var c)) (C.val e z) (C.val e (.var x)) := by
  rw [leafAt, holds_ex, leaves, (embed_surjective C N).exists]
  apply exists_congr
  intro j
  rw [holds_and, greater, holds_neg, holds_eq, holds_wordAt_in d]
  let l := Term.app (.var c) z
  change (d.model.LT (embed C j) (C.unary FixedTree.size_pr (C.val (Assignment.cons j e) l.wk)) ∧
    d.model.Along (C.binary FixedTree.entry_pr (C.val (Assignment.cons j e) l.wk) (embed C j))
      (C.val e (.var x))) ↔ _
  rw [val_wk]
  rfl

end

theorem holds_wordAt (x : Var Γ R) (s : Term Γ N) :
    C.Holds e (wordAt x s) ↔ C.frame.Along (C.val e s) (C.val e (.var x)) :=
  holds_wordAt_in C.indexedFrame x s

theorem holds_leafAt (c x : Var Γ R) (z : Term Γ N) :
    C.Holds e (leafAt x (.app (.var c) z)) ↔
      leaves (C := C.frame) (C.val e (.var c)) (C.val e z) (C.val e (.var x)) :=
  holds_leafAt_in C.indexedFrame c x z

theorem holds_nodeAt (c t : Term Γ R) (r z : Term Γ N) :
    C.Holds e (nodeAt c t r z) ↔
      (op (C := C.frame) (C.val e c)).eval (C.frame.column (C.val e t) (C.val e r)) (C.val e z) := by
  have step (i : Thread C.tower N) :
      C.Holds (Assignment.cons i e) (lookup t.wk r.wk (nextAt z)) ↔
        C.frame.column (C.val e t) (C.val e r)
          (C.binary FixedTree.child_pr (C.val e z) (embed C i)) := by
    rw [holds_lookup,val_wk,val_wk,nextAt,val_app,val_app,val_wk]
    rfl
  rw [nodeAt, holds_or, holds_and, holds_and, holds_neg, holds_eq, val_app, val_zero,
    holds_all, holds_ex, eval_op, (embed_surjective C N).exists, (embed_surjective C N).forall]
  exact or_congr (and_congr Iff.rfl (exists_congr step))
    (and_congr Iff.rfl (forall_congr' step))

theorem holds_table (c x : Var Γ R) (t : Term Γ R) :
    C.Holds e (table c x t) ↔
      (∀ z, C.frame.column (C.val e t) C.zero z ↔ leaves (C := C.frame) (C.val e (.var c)) z (C.val e (.var x))) ∧
      ∀ r z, C.frame.column (C.val e t) (C.succ r) z ↔
        (op (C := C.frame) (C.val e (.var c))).eval (C.frame.column (C.val e t) r) z := by
  rw [table, holds_and]
  apply and_congr
  · rw [holds_all, (embed_surjective C N).forall]
    apply forall_congr'
    intro z
    rw [holds_iff, holds_lookup, holds_leafAt, val_wk]
    rfl
  · rw [holds_all, (embed_surjective C N).forall₂]
    apply forall_congr'
    intro r
    rw [holds_all]
    apply forall_congr'
    intro z
    rw [holds_iff, holds_lookup, holds_nodeAt, val_succ, val_wk, val_wk]
    rfl

theorem holds_evaluate (h : Term Γ N) (c x : Var Γ R) :
    C.Holds e (evaluate h c x) ↔
      ∃ t : Elem C R,
        ((∀ z, C.frame.column t C.zero z ↔ leaves (C := C.frame) (C.val e (.var c)) z (C.val e (.var x))) ∧
          ∀ r z, C.frame.column t (C.succ r) z ↔
            (op (C := C.frame) (C.val e (.var c))).eval (C.frame.column t r) z) ∧
        C.frame.column t (C.val e h) C.zero := by
  rw [evaluate, holds_ex, (embed_surjective C R).exists]
  apply exists_congr
  intro t
  rw [holds_and, holds_table, holds_lookup, val_wk]
  rfl

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.VarTree
