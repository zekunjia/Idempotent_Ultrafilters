module

public import Idempotent_Ultrafilters.FragmentNumbers
public import Idempotent_Ultrafilters.UniformAssignments

/-!
# Uniform tests for finite assignments and shifts

The finite-fragment tests use the same stack representation as bounded
satisfaction. The shift and its auxiliary successor relation are evaluated
in the current domain, without assuming its full replacement scheme.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Bounded

variable {k : ℕ} {w s t x i z : Env k → V}

theorem stack (hw : Expr w) (hs : Expr s) : Test fun _ v => Stack (w v) (s v) := by
  unfold Stack
  apply ball hs
  apply bex Expr.omega
  apply bex hw.weaken.weaken
  exact ((top (k+1)).weaken.pair (top (k+2))).eq (top k).weaken.weaken

theorem stack_succ (hs : Expr s) (ht : Expr t) : Test fun M v => Succ M (s v) (t v) := by
  unfold Succ
  apply allValue
  have d := top k
  exact (d.mem ht.weaken).iff ((d.eq hs.weaken).or (d.mem hs.weaken))

theorem next_cell (hs : Expr s) (hx : Expr x) (hi : Expr i) (hz : Expr z) :
    Test fun M v => NextCell M (s v) (x v) (i v) (z v) := by
  unfold NextCell
  apply ((hi.eq (Expr.nat 0)).and (hz.eq hx)).or
  apply bex Expr.omega
  exact (stack_succ (top k) hi.weaken).and (hs.weaken.relation (top k) hz.weaken)

theorem push (hw : Expr w) (hs : Expr s) (hx : Expr x) (ht : Expr t) :
    Test fun M v => Push M (w v) (s v) (x v) (t v) := by
  unfold Push
  apply ball Expr.omega
  apply ball hw.weaken
  have a := (top k).weaken
  have b := top (k+1)
  exact (ht.weaken.weaken.relation a b).iff
    (next_cell hs.weaken.weaken hx.weaken.weaken a b)

theorem assigned (hw : Expr w) (hs : Expr s) {j : Env k → ℕ}
    (hj : Expr (fun v => nat (j v))) : Test fun _ v => Assigned (w v) (s v) (j v) := by
  unfold Assigned
  apply ball hj
  apply bex hw.weaken
  apply ball hw.weaken.weaken
  have d := top (k+2)
  exact (hs.weaken.weaken.weaken.relation (top k).weaken.weaken d).iff
    (d.eq (top (k+1)).weaken)

theorem judges (hw : Expr w) (ht : Expr t) (P : Set V → Env k → V → Prop)
    (hp : Test fun M (v : Env (k+1)) => P M (drop v) (v 0)) :
    Test fun M v => Judges M (w v) (t v) (P M v) := by
  unfold Judges
  apply allValue
  exact (stack hw.weaken (top k)).imp (((top k).mem ht.weaken).iff hp)

end Idempotent_Ultrafilters.Universe.Fragment
