module

public import Idempotent_Ultrafilters.PureSequence

/-!
# Internal rows of a table of marked Mathias conditions

A row asks a condition to carry a mark below the specified condition,
or to have no common extension with it. The alternative makes the row
dense on the full order whenever the marks are dense below the given
condition.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Pure

open ForcingName Set

variable {M : Set V} {w : Mixed.Family} {W T : V}

def Mark (T : V) (n : ℕ) (q : Cond M w) (z : V) : Prop :=
  ZFSet.pair (nat n) (ZFSet.pair (Mathias.code q.val) z) ∈ T

private def Request (S : Site M (Cond M w)) (W T : V) (p : Cond M w) (n x : V) : Prop :=
  (¬ ∃ y ∈ S.carrier, S.refines y x ∧ S.refines y (S.code p)) ∨
    (S.refines x (S.code p) ∧ ∃ z ∈ W, ZFSet.pair n (ZFSet.pair x z) ∈ T)

private theorem request_def (h : TransitiveZF M) (S : Site M (Cond M w))
    (hW : W ∈ M) (ht : T ∈ M) (p : Cond M w) :
    Definable M fun v : Env 2 => Request S W T p (v 0) (v 1) := by
  have n := first M 1
  have x := (first M 0).weaken
  have u : Term M (fun _ : Env 2 => S.code p) := Term.param (S.internal h p)
  unfold Request
  apply Definable.or
  · apply Definable.neg
    apply Tower.bex h (Term.param S.inside)
    exact (S.test (first M 2) x.weaken).and (S.test (first M 2) u.weaken)
  · apply (S.test x u).and
    apply Tower.bex h (Term.param hW)
    exact (Term.param ht).relation n.weaken (x.weaken.pair (first M 2) h) h

theorem table_rows (h : TransitiveZF M) (hw : family w ∈ M) (hW : W ∈ M)
    (ht : T ∈ M) (p : Cond M w) :
    ∃ d : ℕ → V, omegaGraph d ∈ M ∧ ∀ n (q : Cond M w), Mathias.code q.val ∈ d n ↔
      (¬ ∃ r ≤ q, r ≤ p) ∨ (q ≤ p ∧ ∃ z ∈ W, Mark T n q z) := by
  let S := site h hw
  obtain ⟨R,hr,he⟩ := relation_set h h.infinity S.inside (R := Request S W T p)
    (request_def h S hW ht p)
  let d (n : ℕ) := successors S.carrier R (nat n)
  have hm : omegaGraph d ∈ M := by
    have t := successors_definable h S.inside hr ((first M 0).num h)
    obtain ⟨g,hg,eg⟩ := t.graph_mem h h.infinity
    convert hg using 1
    ext z
    rw [mem_omegaGraph,eg]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨nat i,nat_mem_omega _,by simp [d]⟩
    · rintro ⟨x,hx,e⟩
      obtain ⟨i,rfl⟩ := mem_omega.mp hx
      exact ⟨i,by simpa only [num_nat] using e⟩
  refine ⟨d,hm,fun n q => ?_⟩
  have e : S.code q ∈ d n ↔ Request S W T p (nat n) (S.code q) := by
    rw [show d n = successors S.carrier R (nat n) from rfl,mem_successors,
      and_iff_right (S.point q),he]
    constructor
    · rintro ⟨a,_,b,_,e,eq⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
      exact e
    · exact fun hr' => ⟨_,nat_mem_omega _,_,S.point _,hr',rfl⟩
  refine e.trans (or_congr (not_congr ?_) (and_congr (S.law q p) Iff.rfl))
  constructor
  · rintro ⟨y,hy,eq,ep⟩
    obtain ⟨r,rfl⟩ := (S.elements _).mp hy
    exact ⟨r,(S.law r q).mp eq,(S.law r p).mp ep⟩
  · rintro ⟨r,rq,rp⟩
    exact ⟨_,S.point r,(S.law r q).mpr rq,(S.law r p).mpr rp⟩

end Idempotent_Ultrafilters.Universe.Pure
