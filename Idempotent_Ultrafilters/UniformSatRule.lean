module

public import Idempotent_Ultrafilters.UniformSatStack

/-!
# A single first-order test for local evaluation certificates

Each certificate entry pairs a syntax tree with a set of satisfying
assignments. A non-atomic entry must link to certified extensions for
its immediate subformulas. On the well-founded codes of formulas this
suffices, even though the general test does not check well-formedness.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Bounded

open ForcingName Hierarchy Tower

variable {M : Set V} {k : ℕ}

noncomputable def tag (n : ℕ) (i j : V) : V :=
  ZFSet.pair (nat n) (ZFSet.pair i j)

@[simp] theorem tag_eq {n m : ℕ} {i j a b : V} :
    tag n i j = tag m a b ↔ n = m ∧ i = a ∧ j = b := by
  simp only [tag,ZFSet.pair_inj,nat_inj.eq_iff]

def EqualAt (W i j s : V) :=
  ∃ z ∈ W, ZFSet.pair i z ∈ s ∧ ZFSet.pair j z ∈ s

def MemberAt (W i j s : V) :=
  ∃ z ∈ W, ∃ u ∈ W, ZFSet.pair i z ∈ s ∧ ZFSet.pair j u ∈ s ∧ z ∈ u

def Project (M : Set V) (W U s : V) :=
  ∃ x ∈ W, ∃ t ∈ M, Stack W t ∧ Push M W s x t ∧ t ∈ U

def Branch (M : Set V) (W S r T i j U Y : V) :=
  (r = tag 0 i j ∧ Judges M W T (EqualAt W i j)) ∨
  (r = tag 1 i j ∧ Judges M W T (MemberAt W i j)) ∨
  (r = tag 2 i j ∧ ZFSet.pair i U ∈ S ∧ Judges M W T (fun s => s ∉ U)) ∨
  (r = tag 3 i j ∧ ZFSet.pair i U ∈ S ∧ ZFSet.pair j Y ∈ S ∧
    Judges M W T (fun s => s ∈ U ∧ s ∈ Y)) ∨
  (r = tag 4 i j ∧ ZFSet.pair i U ∈ S ∧ Judges M W T (Project M W U))

def Rule (M : Set V) (W S r T : V) :=
  ∃ i ∈ M, ∃ j ∈ M, ∃ U ∈ M, ∃ Y ∈ M, Branch M W S r T i j U Y

def Certificate (M : Set V) (W S : V) :=
  ∀ r ∈ M, ∀ T ∈ M, ZFSet.pair r T ∈ S → Rule M W S r T

variable {w i j s u : Env k → V}

theorem tag_term (h : TransitiveZF M) (n : ℕ) (hi : Term M i) (hj : Term M j) :
    Term M (fun v => tag n (i v) (j v)) :=
  (Term.param (nat_mem_model h n)).pair (hi.pair hj h) h

theorem equal_def (h : TransitiveZF M) (hw : Term M w) (hi : Term M i) (hj : Term M j)
    (hs : Term M s) : Definable M (fun v => EqualAt (w v) (i v) (j v) (s v)) := by
  unfold EqualAt
  apply bex h hw
  have z := first M k
  exact (hs.weaken.relation hi.weaken z h).and (hs.weaken.relation hj.weaken z h)

theorem member_def (h : TransitiveZF M) (hw : Term M w) (hi : Term M i) (hj : Term M j)
    (hs : Term M s) : Definable M (fun v => MemberAt (w v) (i v) (j v) (s v)) := by
  unfold MemberAt
  apply bex h hw
  apply bex h hw.weaken
  have z := (first M k).weaken
  have a := first M (k+1)
  exact (hs.weaken.weaken.relation hi.weaken.weaken z h).and
    ((hs.weaken.weaken.relation hj.weaken.weaken a h).and (z.mem a))

theorem project_def (h : TransitiveZF M) (hw : Term M w) (hu : Term M u)
    (hs : Term M s) : Definable M (fun v => Project M (w v) (u v) (s v)) := by
  unfold Project
  apply bex h hw
  apply exValue
  have x := (first M k).weaken
  have t := first M (k+1)
  exact (stack_def h hw.weaken.weaken t).and
    ((push_def h hw.weaken.weaken hs.weaken.weaken x t).and (t.mem hu.weaken.weaken))

variable {r t y : Env k → V}

theorem branch_def (h : TransitiveZF M) (hw : Term M w) (hs : Term M s)
    (hr : Term M r) (ht : Term M t) (hi : Term M i) (hj : Term M j)
    (hu : Term M u) (hy : Term M y) :
    Definable M (fun v => Branch M (w v) (s v) (r v) (t v) (i v) (j v) (u v) (y v)) := by
  have a (n : ℕ) := hr.eq (tag_term h n hi hj)
  have b := hs.relation hi hu h
  have c := hs.relation hj hy h
  have z := first M k
  unfold Branch
  apply Definable.or
  · apply (a 0).and
    exact judges_def h hw ht (fun v => EqualAt (w v) (i v) (j v))
      (equal_def h hw.weaken hi.weaken hj.weaken z)
  apply Definable.or
  · apply (a 1).and
    exact judges_def h hw ht (fun v => MemberAt (w v) (i v) (j v))
      (member_def h hw.weaken hi.weaken hj.weaken z)
  apply Definable.or
  · apply (a 2).and
    apply b.and
    exact judges_def h hw ht (fun v f => f ∉ u v) (z.mem hu.weaken).neg
  apply Definable.or
  · apply (a 3).and
    apply b.and
    apply c.and
    exact judges_def h hw ht (fun v f => f ∈ u v ∧ f ∈ y v)
      ((z.mem hu.weaken).and (z.mem hy.weaken))
  apply (a 4).and
  apply b.and
  exact judges_def h hw ht (fun v => Project M (w v) (u v))
    (project_def h hw.weaken hu.weaken z)

theorem rule_def (h : TransitiveZF M) (hw : Term M w) (hs : Term M s)
    (hr : Term M r) (ht : Term M t) :
    Definable M (fun v => Rule M (w v) (s v) (r v) (t v)) := by
  unfold Rule
  apply exValue
  apply exValue
  apply exValue
  apply exValue
  exact branch_def h hw.weaken.weaken.weaken.weaken hs.weaken.weaken.weaken.weaken
    hr.weaken.weaken.weaken.weaken ht.weaken.weaken.weaken.weaken
    (first M k).weaken.weaken.weaken (first M (k+1)).weaken.weaken
    (first M (k+2)).weaken (first M (k+3))

theorem certificate_def (h : TransitiveZF M) (hw : Term M w) (hs : Term M s) :
    Definable M (fun v => Certificate M (w v) (s v)) := by
  unfold Certificate
  apply allValue
  apply allValue
  have a := (first M k).weaken
  have b := first M (k+1)
  exact (hs.weaken.weaken.relation a b h).imp
    (rule_def h hw.weaken.weaken hs.weaken.weaken a b)

end Idempotent_Ultrafilters.Universe.Bounded

namespace Idempotent_Ultrafilters.Universe

open ForcingName Bounded

/-- Satisfaction test with output x and parameter a in the set domain W.
The certificate and witnessing relations are all internal to M. -/
def localTruth (M : Set V) (r W x a : V) : Prop :=
  ∃ S ∈ M, Certificate M W S ∧ ∃ T ∈ M, ZFSet.pair r T ∈ S ∧
    ∃ s ∈ M, Stack W s ∧ Start W s x a ∧ s ∈ T

theorem localTruth_def {M : Set V} (h : TransitiveZF M) {k : ℕ} {r w x a : Env k → V}
    (hr : Term M r) (hw : Term M w) (hx : Term M x) (ha : Term M a) :
    Definable M (fun v => localTruth M (r v) (w v) (x v) (a v)) := by
  unfold localTruth
  apply Hierarchy.exValue
  have S := first M k
  apply (certificate_def h hw.weaken S).and
  apply Hierarchy.exValue
  have T := first M (k+1)
  apply (S.weaken.relation hr.weaken.weaken T h).and
  apply Hierarchy.exValue
  have s := first M (k+2)
  have w' := hw.weaken.weaken.weaken
  exact (stack_def h w' s).and
    ((start_def h w' s hx.weaken.weaken.weaken ha.weaken.weaken.weaken).and (s.mem T.weaken))

end Idempotent_Ultrafilters.Universe
