module

public import Idempotent_Ultrafilters.FragmentEval
public import Idempotent_Ultrafilters.FragmentLevelsBase

/-! # Absolute definable subsets and levels in finite fragments -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Set Filter

variable {M N : Set V}

open Bounded RelativeL

variable {k : ℕ} {y a : Env k → V}

theorem recorded (hy : Expr y) (ha : Expr a) :
    Test fun M v => Recorded M (y v) (a v) := by
  unfold Recorded
  apply (ha.sub hy).and
  apply exNat
  apply exValue
  have n := (top k).num.weaken
  have r := top (k+1)
  apply (wellFormed n.succ r).and
  apply exValue
  have s := top (k+2)
  have w := hy.weaken.weaken.weaken
  apply (assigned w s n.weaken).and
  apply ball w
  have x := top (k+3)
  exact (x.mem ha.weaken.weaken.weaken.weaken).iff
    (realizes w.weaken r.weaken.weaken s.weaken x)

theorem step_test (hy : Expr y) (ha : Expr a) :
    Test fun _ v => a v ∈ RelativeL.step (y v) := by
  apply (recorded hy ha).congr'
  filter_upwards [complete,hy.closed] with M c my v hv
  exact (recorded_iff_of_complete c.2.1 (my v hv) (c.2.2 _ (my v hv))).trans mem_step.symm

private def Cut (M : Set V) (W r s : V) : Prop :=
  ∃ A ∈ M, A ⊆ W ∧ ∀ x ∈ W, x ∈ A ↔ Realizes M W r s x

private theorem cuts : ∀ᶠ M in fragments, ∀ W ∈ M, ∀ r ∈ M, ∀ s ∈ M, Cut M W r s := by
  have t : Test fun M (v : Env 3) => Cut M (v 0) (v 1) (v 2) := by
    unfold Cut
    apply exValue
    apply ((top 3).sub (Expr.var 1)).and
    apply ball (Expr.var 1)
    exact ((top 4).mem (Expr.var 1)).iff
      (realizes (Expr.var 2) (Expr.var 3) (Expr.var 4) (top 4))
  have e := t.transfer (by
    intro M h v hv
    have d := realizes_def h (Term.param (hv 0)) (Term.param (hv 1)) (Term.param (hv 2))
      (first M 0)
    obtain ⟨A,ma,eq⟩ := d.separate h (hv 0)
    exact ⟨_,ma,fun x hx => ((eq x).mp hx).1,fun x hx => (eq x).trans (and_iff_right hx)⟩)
  filter_upwards [e] with M b W mw r mr s ms
  exact b ![W,r,s] (Definable.cons_mem mw
    (Definable.cons_mem mr (Definable.cons_mem ms (fun i => Fin.elim0 i))))

theorem inside : ∀ᶠ M in fragments, ∀ W ∈ M, ∀ A ∈ RelativeL.step W, A ∈ M := by
  filter_upwards [complete,cuts] with M c t W mw A ha
  obtain ⟨sub,_,r,mr,_,s,ms,_,eq⟩ :=
    (recorded_iff_of_complete c.2.1 mw (c.2.2 W mw)).mpr (mem_step.mp ha)
  obtain ⟨B,mb,sb,eb⟩ := t W mw r mr s ms
  have same : A = B := by
    ext x
    exact ⟨fun e => (eb x (sub e)).mpr ((eq x (sub e)).mp e),
      fun e => (eq x (sb e)).mpr ((eb x (sb e)).mp e)⟩
  rwa [same]

theorem Expr.step (hy : Expr y) : Expr fun v => RelativeL.step (y v) := by
  apply of_membership (fun _ h v hv => step_mem h (at_zf hy.closed h v hv))
    (step_test hy.weaken (top k))
  filter_upwards [inside,hy.closed] with M f my v hv using f _ (my v hv)

theorem Expr.level (ha : Expr a) : Expr fun v => RelativeL.level ∅ (a v) :=
  level_of_step (fun e => e.step) Expr.empty ha

end Idempotent_Ultrafilters.Universe.Fragment
