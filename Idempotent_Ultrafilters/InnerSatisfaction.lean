module

public import Idempotent_Ultrafilters.InnerLanguage
public import Idempotent_Ultrafilters.UniformSatRule

/-! # Uniform satisfaction uses only numerical parameters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Restricted

open Bounded
variable {K : Set V} [IncludesNumbers K] {k : ℕ}

variable {w a b u z : Env k → V}

theorem stack_named (h : TransitiveZF M) (hw : Expr M K w) (ha : Expr M K a) :
    Named M K (fun v => Stack (w v) (a v)) := by
  unfold Stack
  apply Expr.allIn h ha
  apply Expr.someIn h (Expr.omega h)
  apply Expr.someIn h hw.weaken.weaken
  exact ((top M K (k+1)).weaken.pair (top M K (k+2)) h).eq (top M K k).weaken.weaken

omit [IncludesNumbers K] in
theorem succ_named (ha : Expr M K a) (hb : Expr M K b) :
    Named M K (fun v => Succ M (a v) (b v)) := by
  unfold Succ
  apply Named.allValue
  have d := top M K k
  exact (d.mem hb.weaken).iff ((d.eq ha.weaken).or (d.mem ha.weaken))

theorem next_named (h : TransitiveZF M) (ha : Expr M K a) (hu : Expr M K u)
    (hb : Expr M K b) (hz : Expr M K z) :
    Named M K (fun v => NextCell M (a v) (u v) (b v) (z v)) := by
  unfold NextCell
  apply ((hb.eq (Expr.numeral h 0)).and (hz.eq hu)).or
  apply Expr.someIn h (Expr.omega h)
  have d := top M K k
  exact (succ_named d hb.weaken).and (ha.weaken.relation d hz.weaken h)

theorem push_named (h : TransitiveZF M) (hw : Expr M K w) (ha : Expr M K a)
    (hu : Expr M K u) (hb : Expr M K b) :
    Named M K (fun v => Push M (w v) (a v) (u v) (b v)) := by
  unfold Push
  apply Expr.allIn h (Expr.omega h)
  apply Expr.allIn h hw.weaken
  have i := (top M K k).weaken
  have d := top M K (k+1)
  exact (hb.weaken.weaken.relation i d h).iff
    (next_named h ha.weaken.weaken hu.weaken.weaken i d)

theorem start_named (h : TransitiveZF M) {w f u a : Env k → V}
    (hw : Expr M K w) (hf : Expr M K f) (hu : Expr M K u) (ha : Expr M K a) :
    Named M K (fun v => Start (w v) (f v) (u v) (a v)) := by
  have z := top M K k
  unfold Start
  apply Named.and
  · apply Expr.allIn h hw
    exact (hf.weaken.relation (Expr.numeral h 0) z h).iff (z.eq hu.weaken)
  · apply Expr.allIn h hw
    exact (hf.weaken.relation (Expr.numeral h 1) z h).iff (z.eq ha.weaken)

theorem judges_named (h : TransitiveZF M) {w t : Env k → V} (hw : Expr M K w)
    (ht : Expr M K t) (P : Env k → V → Prop)
    (hp : Named M K (fun v : Env (k+1) => P (drop v) (v 0))) :
    Named M K fun v => Judges M (w v) (t v) (P v) := by
  unfold Judges
  apply Named.allValue
  exact (stack_named h hw.weaken (top M K k)).imp (((top M K k).mem ht.weaken).iff hp)

variable {w i j s u : Env k → V}

theorem tag_named (h : TransitiveZF M) (n : ℕ) (hi : Expr M K i) (hj : Expr M K j) :
    Expr M K (fun v => tag n (i v) (j v)) :=
  (Expr.numeral h n).pair (hi.pair hj h) h

omit [IncludesNumbers K] in
theorem equal_named (h : TransitiveZF M) (hw : Expr M K w) (hi : Expr M K i) (hj : Expr M K j)
    (hs : Expr M K s) : Named M K (fun v => EqualAt (w v) (i v) (j v) (s v)) := by
  unfold EqualAt
  apply Expr.someIn h hw
  have z := top M K k
  exact (hs.weaken.relation hi.weaken z h).and (hs.weaken.relation hj.weaken z h)

omit [IncludesNumbers K] in
theorem member_named (h : TransitiveZF M) (hw : Expr M K w) (hi : Expr M K i) (hj : Expr M K j)
    (hs : Expr M K s) : Named M K (fun v => MemberAt (w v) (i v) (j v) (s v)) := by
  unfold MemberAt
  apply Expr.someIn h hw
  apply Expr.someIn h hw.weaken
  have z := (top M K k).weaken
  have a := top M K (k+1)
  exact (hs.weaken.weaken.relation hi.weaken.weaken z h).and
    ((hs.weaken.weaken.relation hj.weaken.weaken a h).and (z.mem a))

theorem project_named (h : TransitiveZF M) (hw : Expr M K w) (hu : Expr M K u)
    (hs : Expr M K s) : Named M K (fun v => Project M (w v) (u v) (s v)) := by
  unfold Project
  apply Expr.someIn h hw
  apply Named.someValue
  have x := (top M K k).weaken
  have t := top M K (k+1)
  exact (stack_named h hw.weaken.weaken t).and
    ((push_named h hw.weaken.weaken hs.weaken.weaken x t).and (t.mem hu.weaken.weaken))

variable {r t y : Env k → V}

theorem branch_named (h : TransitiveZF M) (hw : Expr M K w) (hs : Expr M K s)
    (hr : Expr M K r) (ht : Expr M K t) (hi : Expr M K i) (hj : Expr M K j)
    (hu : Expr M K u) (hy : Expr M K y) :
    Named M K (fun v => Branch M (w v) (s v) (r v) (t v) (i v) (j v) (u v) (y v)) := by
  have a (n : ℕ) := hr.eq (tag_named h n hi hj)
  have b := hs.relation hi hu h
  have c := hs.relation hj hy h
  have z := top M K k
  unfold Branch
  apply Named.or
  · apply (a 0).and
    exact judges_named h hw ht (fun v => EqualAt (w v) (i v) (j v))
      (equal_named h hw.weaken hi.weaken hj.weaken z)
  apply Named.or
  · apply (a 1).and
    exact judges_named h hw ht (fun v => MemberAt (w v) (i v) (j v))
      (member_named h hw.weaken hi.weaken hj.weaken z)
  apply Named.or
  · apply (a 2).and
    apply b.and
    exact judges_named h hw ht (fun v f => f ∉ u v) (z.mem hu.weaken).neg
  apply Named.or
  · apply (a 3).and
    apply b.and
    apply c.and
    exact judges_named h hw ht (fun v f => f ∈ u v ∧ f ∈ y v)
      ((z.mem hu.weaken).and (z.mem hy.weaken))
  apply (a 4).and
  apply b.and
  exact judges_named h hw ht (fun v => Project M (w v) (u v))
    (project_named h hw.weaken hu.weaken z)

theorem rule_named (h : TransitiveZF M) (hw : Expr M K w) (hs : Expr M K s)
    (hr : Expr M K r) (ht : Expr M K t) :
    Named M K (fun v => Rule M (w v) (s v) (r v) (t v)) := by
  unfold Rule
  apply Named.someValue
  apply Named.someValue
  apply Named.someValue
  apply Named.someValue
  exact branch_named h hw.weaken.weaken.weaken.weaken hs.weaken.weaken.weaken.weaken
    hr.weaken.weaken.weaken.weaken ht.weaken.weaken.weaken.weaken
    (top M K k).weaken.weaken.weaken (top M K (k+1)).weaken.weaken
    (top M K (k+2)).weaken (top M K (k+3))

theorem certificate_named (h : TransitiveZF M) (hw : Expr M K w) (hs : Expr M K s) :
    Named M K (fun v => Certificate M (w v) (s v)) := by
  unfold Certificate
  apply Named.allValue
  apply Named.allValue
  have a := (top M K k).weaken
  have b := top M K (k+1)
  exact (hs.weaken.weaken.relation a b h).imp
    (rule_named h hw.weaken.weaken hs.weaken.weaken a b)

theorem localTruth_named (h : TransitiveZF M) {r w x a : Env k → V}
    (hr : Expr M K r) (hw : Expr M K w) (hx : Expr M K x) (ha : Expr M K a) :
    Named M K (fun v => localTruth M (r v) (w v) (x v) (a v)) := by
  unfold localTruth
  apply Named.someValue
  have S := top M K k
  apply (certificate_named h hw.weaken S).and
  apply Named.someValue
  have T := top M K (k+1)
  apply (S.weaken.relation hr.weaken.weaken T h).and
  apply Named.someValue
  have s := top M K (k+2)
  have w' := hw.weaken.weaken.weaken
  exact (stack_named h w' s).and
    ((start_named h w' s hx.weaken.weaken.weaken ha.weaken.weaken.weaken).and (s.mem T.weaken))

end Restricted

end Idempotent_Ultrafilters.Universe
