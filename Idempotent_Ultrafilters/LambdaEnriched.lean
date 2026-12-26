module

public import Idempotent_Ultrafilters.LambdaTruthRows
public import Idempotent_Ultrafilters.LambdaEnrichedTable

/-! # Disagreement for bounded tree evaluations with one bit per address -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

open Chain Frame.VarTree

variable {C : Chain} {Γ : Ctx} {e : Assignment C.tower Γ}

namespace VarTree

open FixedTree (leafAt nextAt)

def node (c v : Term Γ R) (z : Term Γ N) : Form Γ :=
  let b := Form.eq (.app c z) .zero
  let p := Form.eq (.app v.wk (nextAt z)) .zero
  (b.and (.ex N p)).or (b.neg.and (.all N p))

def atHeight (h : Term Γ N) (c x : Var Γ R) (v : Term Γ R) : Form Γ :=
  let z : Term (N::Γ) N := .var .zero
  let d := Term.app (.prim depth_pr) z
  let a := Form.eq (.app v.wk z) .zero
  .and (isSet v) (.and
    (.all N (.imp (.eq d h.wk) (a.iff (leafAt x.succ (.app (.var c.succ) z)))))
    (.all N (.imp (greater h.wk d) (a.iff (node (.var c.succ) v.wk z)))))

/-- A single binary real evaluates the nodes down to height h and accepts the root. -/
def bounded (h : Term Γ N) (c x : Var Γ R) : Form Γ :=
  .ex R (.and (atHeight h.wk c.succ x.succ (.var .zero))
    (.eq (.app (.var .zero) .zero) .zero))

section

variable {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
  {e : Assignment C.tower Γ} (d : C.Framed indexed)

theorem holds_node_in (c v : Term Γ R) (z : Term Γ N) :
    C.Holds e (node c v z) ↔
      (op (C := d.model) (C.val e c)).eval (fun w => apply C (C.val e v) w = C.zero) (C.val e z) := by
  have step (i : Thread C.tower N) :
      C.Holds (Assignment.cons i e) (.eq (.app v.wk (nextAt z)) .zero) ↔
        apply C (C.val e v) (C.binary FixedTree.child_pr (C.val e z) (embed C i)) = C.zero := by
    rw [holds_eq,val_app,val_wk,nextAt,val_app,val_app,val_wk]
    rfl
  rw [node, holds_or, holds_and, holds_and, holds_neg, holds_eq, val_app, val_zero,
    holds_all, holds_ex, eval_op, (embed_surjective C N).exists, (embed_surjective C N).forall]
  exact or_congr (and_congr Iff.rfl (exists_congr step))
    (and_congr Iff.rfl (forall_congr' step))

theorem holds_atHeight_in (h : Term Γ N) (c x : Var Γ R) (v : Term Γ R) :
    C.Holds e (atHeight h c x v) ↔
      AtHeight (C := d.model) (C.val e h) (C.val e (.var c)) (C.val e (.var x)) (C.val e v) := by
  rw [atHeight, holds_and, d.holds_isSet, holds_and, AtHeight]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · rw [holds_all, (embed_surjective C N).forall]
    apply forall_congr'
    intro z
    rw [holds_imp, holds_eq, val_wk, holds_iff, holds_eq, val_app (v.wk (τ := N)), val_wk,
      holds_leafAt_in d]
    rfl
  · rw [holds_all, (embed_surjective C N).forall]
    apply forall_congr'
    intro z
    rw [holds_imp, greater, holds_neg, holds_eq, val_app, val_app, val_wk, holds_iff, holds_eq,
      val_app (v.wk (τ := N)), val_wk, holds_node_in d, val_wk]
    rfl

theorem holds_bounded_in (h : Term Γ N) (c x : Var Γ R) :
    C.Holds e (bounded h c x) ↔
      ∃ V, AtHeight (C := d.model) (C.val e h) (C.val e (.var c)) (C.val e (.var x)) V ∧
        apply C V C.zero = C.zero := by
  rw [bounded, holds_ex, (embed_surjective C R).exists]
  apply exists_congr
  intro V
  rw [holds_and, holds_atHeight_in d, val_wk, holds_eq]
  rfl

end

theorem holds_node (c v : Term Γ R) (z : Term Γ N) :
    C.Holds e (node c v z) ↔
      (op (C := C.frame) (C.val e c)).eval (fun w => apply C (C.val e v) w = C.zero) (C.val e z) :=
  holds_node_in C.indexedFrame c v z

theorem holds_atHeight (h : Term Γ N) (c x : Var Γ R) (v : Term Γ R) :
    C.Holds e (atHeight h c x v) ↔
      AtHeight (C := C.frame) (C.val e h) (C.val e (.var c)) (C.val e (.var x)) (C.val e v) :=
  holds_atHeight_in C.indexedFrame h c x v

theorem holds_bounded (h : Term Γ N) (c x : Var Γ R) :
    C.Holds e (bounded h c x) ↔
      ∃ V, AtHeight (C := C.frame) (C.val e h) (C.val e (.var c)) (C.val e (.var x)) V ∧
        apply C V C.zero = C.zero :=
  holds_bounded_in C.indexedFrame h c x

theorem holds_bounded_iff {u : Elem C F} (hu : C.Free u) (ht : C.frame.Truth)
    (h : Term Γ N) (c x : Var Γ R) :
    C.Holds e (bounded h c x) ↔ C.Holds e (evaluate h c x) := by
  rw [holds_bounded, holds_evaluate]
  exact root_iff hu.frameFree.toProjects ht.iterations _ _ _

end VarTree

def boundedTreeUniform : Form [] :=
  uniformSentence (VarTree.bounded (.var (.succ .zero)) (.succ (.succ .zero)) .zero)

theorem bounded_trees : Proves [truth] boundedTreeUniform := by
  apply complete
  intro D a prem
  have ht := holds_truth.mp (prem truth (by simp))
  simp only [boundedTreeUniform,uniformSentence,holds_all,holds_imp]
  intro u c n h
  have d := tree_disagreement ht h (.succ .zero) (.var .zero)
  rw [holds_disagreement] at d ⊢
  obtain ⟨X,b,k⟩ := d
  refine ⟨X,b,?_⟩
  rw [VarTree.holds_bounded_iff (free_of_holds h) ht]
  exact k

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
