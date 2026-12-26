module

public import Idempotent_Ultrafilters.PureTableRows
public import Idempotent_Ultrafilters.PureMeet

/-!
# Fusion and reading of a decision table

A single internal member meets all rows of the table below a prescribed
condition. If conditions fitting that member cannot assign conflicting
values to a row, the sequence of values itself belongs to the model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Pure

open ForcingName Set

variable {M : Set V} {w : Mixed.Family} {W T : V} {A : Set ℕ}

theorem table_fusion (h : TransitiveZF M) (hc : InternalChoice M) (hw : family w ∈ M)
    (hs : SelectiveOn M w) (hW : W ∈ M) (ht : T ∈ M) (p : Cond M w)
    (he : ∀ n q, q ≤ p → ∃ r ≤ q, ∃ z ∈ W, Mark T n r z) :
    ∃ A ∈ w, p ∈ through M w A ∧
      ∀ n, ∃ q ∈ through M w A, q ≤ p ∧ ∃ z ∈ W, Mark T n q z := by
  obtain ⟨d,hd,ed⟩ := table_rows h hw hW ht p
  have dense (n : ℕ) : ForcingName.Dense {q : Cond M w | Mathias.code q.val ∈ d n} := by
    intro q
    by_cases e : ∃ r ≤ q, r ≤ p
    · obtain ⟨r,rq,rp⟩ := e
      obtain ⟨s,sr,mark⟩ := he n r rp
      exact ⟨s,(ed n s).mpr (Or.inr ⟨sr.trans rp,mark⟩),sr.trans rq⟩
    · exact ⟨q,(ed n q).mpr (Or.inl e),le_rfl⟩
  have hit (n : ℕ) : ∃ A ∈ w, Sweeps M w (d n) A := by
    have dn : d n ∈ M := Site.child_inside h hd (pair_mem_omegaGraph.mpr rfl)
    obtain ⟨A,ha,e⟩ := sweep h hc hw hs dn (dense n)
    exact ⟨A,ha,fun X _ => e X⟩
  obtain ⟨A,ha,hp,e⟩ := sweep_through h hc hw hs hd hit p
  have hi := large_infinite h hs.1 ha
  refine ⟨A,ha,hp,fun n => ?_⟩
  obtain ⟨q,hq,hq'⟩ := e n A (hs.1.subset ha) hi (by simp)
  obtain ⟨r,_,rq,rp⟩ := (through_filter h hs.1 hi).common hq hp
  exact ⟨q,hq,((ed n q).mp hq').resolve_left fun bad => bad ⟨r,rq,rp⟩⟩

private def Recorded (M : Set V) (w : Mixed.Family) (T : V) (p : Cond M w) (A : Set ℕ)
    (i z : V) : Prop :=
  ∃ s ∈ reals M, ∃ B ∈ reals M, Mathias.Valid s B ∧ B ∈ w ∧ s ⊆ A ∧ A ⊆ s ∪ B ∧
    Mathias.Refines M (ZFSet.pair (real s) (real B)) (Mathias.code p.val) ∧
    ZFSet.pair i (ZFSet.pair (ZFSet.pair (real s) (real B)) z) ∈ T

private theorem recorded_def (h : TransitiveZF M) (hw : family w ∈ M)
    (ht : T ∈ M) (p : Cond M w) (ha : A ∈ reals M) :
    Definable M fun v : Env 2 => Recorded M w T p A (v 0) (v 1) := by
  unfold Recorded
  apply exReal h
  apply exReal h
  have i := (first M 1).weaken.weaken
  have z := (first M 0).weaken.weaken.weaken
  have s := ((first M 2).toReal h).weaken
  have b := (first M 3).toReal h
  have x : RealTerm M (fun _ : Env 4 => A) := Term.param ha
  have hp : Mathias.code p.val ∈ M := (site h hw).internal h p
  apply (Mathias.valid_def h s b).and
  apply ((b.mem (Term.param hw)).congr fun _ _ => mem_family).and
  apply (subsetReal h s x).and
  apply (subsetReal h x (Ramp.join h s b)).and
  exact (Mathias.refines_def h (s.pair b h) (Term.param hp)).and
    ((Term.param ht).relation i ((s.pair b h).pair z h) h)

private theorem recorded_iff (h : TransitiveZF M) (p : Cond M w) (n : ℕ) (z : V) :
    Recorded M w T p A (nat n) z ↔ ∃ q ∈ through M w A, q ≤ p ∧ Mark T n q z := by
  constructor
  · rintro ⟨s,_,B,hB,⟨fin,inf,lt⟩,hb,e,f,hr,hm⟩
    let q : Cond M w := ⟨⟨s,fin,B,hB,inf,lt⟩,hb⟩
    exact ⟨q,⟨e,f⟩,((Mathias.site h).law q.val p.val).mp hr,hm⟩
  · rintro ⟨q,hq,le,hm⟩
    exact ⟨_,Two.finite_real h q.val.fin,_,q.val.mem,⟨q.val.fin,q.val.inf,q.val.lt⟩,
      q.property,hq.1,hq.2,((Mathias.site h).law q.val p.val).mpr le,hm⟩

theorem table_graph (h : TransitiveZF M) (hw : family w ∈ M) (hW : W ∈ M) (ht : T ∈ M)
    (p : Cond M w) (ha : A ∈ reals M)
    (he : ∀ n, ∃ q ∈ through M w A, q ≤ p ∧ ∃ z ∈ W, Mark T n q z)
    (hu : ∀ n, ∀ q ∈ through M w A, q ≤ p → ∀ r ∈ through M w A, r ≤ p →
      ∀ z ∈ W, ∀ y ∈ W, Mark T n q z → Mark T n r y → z = y) :
    ∃ g, omegaGraph g ∈ M ∧
      ∀ n, ∃ q ∈ through M w A, q ≤ p ∧ g n ∈ W ∧ Mark T n q (g n) := by
  choose q hq le g hg hm using he
  refine ⟨g,?_,fun n => ⟨q n,hq n,le n,hg n,hm n⟩⟩
  obtain ⟨R,hr,er⟩ := relation_set h h.infinity hW (R := Recorded M w T p A)
    (recorded_def h hw ht p ha)
  convert hr using 1
  ext x
  rw [mem_omegaGraph,er]
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨_,nat_mem_omega n,_,hg n,(recorded_iff h p n _).mpr
      ⟨q n,hq n,le n,hm n⟩,rfl⟩
  · rintro ⟨i,hi,z,hz,rec',rfl⟩
    obtain ⟨n,rfl⟩ := mem_omega.mp hi
    obtain ⟨r,hR,hrp,hmark⟩ := (recorded_iff h p n _).mp rec'
    exact ⟨n,congrArg (ZFSet.pair (nat n))
      (hu n _ (hq n) (le n) r hR hrp _ (hg n) z hz (hm n) hmark)⟩

end Idempotent_Ultrafilters.Universe.Pure
