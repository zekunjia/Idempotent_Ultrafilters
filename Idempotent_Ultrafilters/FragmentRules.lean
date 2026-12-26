module

public import Idempotent_Ultrafilters.FragmentStack
public import Idempotent_Ultrafilters.FragmentSyntax

/-!
# Uniform tests for satisfaction certificates

Each table entry is checked against one of five syntax cases. Quantifiers
over assignments and over the witnessing tables range over the domain of
the fragment. No external validity test is built into the rules.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Bounded

variable {k : ℕ} {w s r t i j u y x : Env k → V}

theorem equal_at (hw : Expr w) (hi : Expr i) (hj : Expr j) (hs : Expr s) :
    Test fun _ v => EqualAt (w v) (i v) (j v) (s v) := by
  unfold EqualAt
  apply bex hw
  exact (hs.weaken.relation hi.weaken (top k)).and (hs.weaken.relation hj.weaken (top k))

theorem member_at (hw : Expr w) (hi : Expr i) (hj : Expr j) (hs : Expr s) :
    Test fun _ v => MemberAt (w v) (i v) (j v) (s v) := by
  unfold MemberAt
  apply bex hw
  apply bex hw.weaken
  have a := (top k).weaken
  have b := top (k+1)
  exact (hs.weaken.weaken.relation hi.weaken.weaken a).and
    ((hs.weaken.weaken.relation hj.weaken.weaken b).and (a.mem b))

theorem project (hw : Expr w) (hu : Expr u) (hs : Expr s) :
    Test fun M v => Project M (w v) (u v) (s v) := by
  unfold Project
  apply bex hw
  apply exValue
  have b := top (k+1)
  exact (stack hw.weaken.weaken b).and
    ((push hw.weaken.weaken hs.weaken.weaken (top k).weaken b).and (b.mem hu.weaken.weaken))

theorem branch (hw : Expr w) (hs : Expr s) (hr : Expr r) (ht : Expr t) (hi : Expr i)
    (hj : Expr j) (hu : Expr u) (hy : Expr y) :
    Test fun M v => Branch M (w v) (s v) (r v) (t v) (i v) (j v) (u v) (y v) := by
  have node (n : ℕ) := hr.eq (Expr.tag n hi hj)
  have a := hs.relation hi hu
  have b := hs.relation hj hy
  have z := top k
  unfold Branch
  apply Test.or
  · apply (node 0).and
    exact judges hw ht (fun _ v => EqualAt (w v) (i v) (j v))
      (equal_at hw.weaken hi.weaken hj.weaken z)
  apply Test.or
  · apply (node 1).and
    exact judges hw ht (fun _ v => MemberAt (w v) (i v) (j v))
      (member_at hw.weaken hi.weaken hj.weaken z)
  apply Test.or
  · apply (node 2).and
    apply a.and
    exact judges hw ht (fun _ v f => f ∉ u v) (z.mem hu.weaken).neg
  apply Test.or
  · apply (node 3).and
    apply a.and
    apply b.and
    exact judges hw ht (fun _ v f => f ∈ u v ∧ f ∈ y v)
      ((z.mem hu.weaken).and (z.mem hy.weaken))
  apply (node 4).and
  apply a.and
  exact judges hw ht (fun M v => Project M (w v) (u v))
    (project hw.weaken hu.weaken z)

theorem rule (hw : Expr w) (hs : Expr s) (hr : Expr r) (ht : Expr t) :
    Test fun M v => Rule M (w v) (s v) (r v) (t v) := by
  unfold Rule
  apply exValue
  apply exValue
  apply exValue
  apply exValue
  exact branch hw.weaken.weaken.weaken.weaken hs.weaken.weaken.weaken.weaken
    hr.weaken.weaken.weaken.weaken ht.weaken.weaken.weaken.weaken
    (top k).weaken.weaken.weaken (top (k+1)).weaken.weaken (top (k+2)).weaken (top (k+3))

theorem certificate (hw : Expr w) (hs : Expr s) :
    Test fun M v => Certificate M (w v) (s v) := by
  unfold Certificate
  apply allValue
  apply allValue
  have a := (top k).weaken
  have b := top (k+1)
  exact (hs.weaken.weaken.relation a b).imp (rule hw.weaken.weaken hs.weaken.weaken a b)

theorem certified (hw : Expr w) (hr : Expr r) :
    Test fun M v => Certified M (w v) (r v) := by
  unfold Certified
  apply exValue
  apply (certificate hw.weaken (top k)).and
  apply exValue
  exact (top k).weaken.relation hr.weaken.weaken (top (k+1))

theorem realizes (hw : Expr w) (hr : Expr r) (hs : Expr s) (hx : Expr x) :
    Test fun M v => Realizes M (w v) (r v) (s v) (x v) := by
  unfold Realizes
  apply exValue
  apply (certificate hw.weaken (top k)).and
  apply exValue
  apply ((top k).weaken.relation hr.weaken.weaken (top (k+1))).and
  apply exValue
  have a := hw.weaken.weaken.weaken
  have b := top (k+2)
  exact (stack a b).and ((push a hs.weaken.weaken.weaken hx.weaken.weaken.weaken b).and
    (b.mem (top (k+1)).weaken))

end Idempotent_Ultrafilters.Universe.Fragment
