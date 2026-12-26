module

public import Idempotent_Ultrafilters.MathiasSiteBase

/-!
# Recovering a Mathias generic from its real

The union of the stems is infinite by ground-coded dense requirements.
A generic filter contains precisely the conditions whose basic sets
contain this infinite real.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mathias

open ForcingName Set

variable {M : Set V} {G : Set (Condition M)}

def path (G : Set (Condition M)) := {i | ∃ p ∈ G, i ∈ p.s}

theorem path_bounds (hg : IsFilter G) {p : Condition M} (hp : p ∈ G) :
    p.s ⊆ path G ∧ path G ⊆ p.s ∪ p.A := by
  refine ⟨fun _ hi => ⟨p,hp,hi⟩,?_⟩
  rintro i ⟨q,hq,hi⟩
  obtain ⟨r,_,hrp,hrq⟩ := hg.common hp hq
  exact hrp.2.1 (hrq.1 hi)

theorem path_real (h : TransitiveZF M) (hg : (site h).GroundGeneric G) :
    path G ∈ reals ((site h).ext G) := by
  let N := (site h).ext G
  have hn := (site h).generic_extension h hg
  have ht := (site h).generic_mem h hg.1
  have hs := (site h).includes h hg.1
  have test : Definable N (fun v : Env 1 =>
      ∃ s ∈ reals N, ∃ A ∈ reals N,
        ZFSet.pair (real s) (real A) ∈ ZFSet.range (fun p : G => (site h).code p.val) ∧
        num (v 0) ∈ s) := by
    apply exReal hn
    apply exReal hn
    have s := ((first N 1).toReal hn).weaken
    have A := (first N 2).toReal hn
    exact ((Term.param ht).relation s A hn).and
      (FilterTest.digit ((first N 0).num hn).lift.lift s)
  have e : Definable N (fun v : Env 1 => num (v 0) ∈ path G) := by
    apply test.congr
    intro v _
    constructor
    · rintro ⟨s,_,A,_,hp,hi⟩
      obtain ⟨p,ep⟩ := ZFSet.mem_range.mp hp
      have eq : p.val.s = s := real_inj (ZFSet.pair_inj.mp ep).1
      exact ⟨_,p.property,eq.symm ▸ hi⟩
    · rintro ⟨p,hp,hi⟩
      refine ⟨p.s,hs (Two.finite_real h p.fin),p.A,hs p.mem,?_,hi⟩
      exact ZFSet.mem_range.mpr ⟨⟨p,hp⟩,rfl⟩
  exact (realAbstraction hn (fun _ : Env 0 => fun i => i ∈ path G) e).closed
    Fin.elim0 (fun i => Fin.elim0 i)

theorem extend (h : TransitiveZF M) (p : Condition M) {j : ℕ} (hj : j ∈ p.A) :
    ∃ q ≤ p, q.s = insert j p.s ∧ q.A = p.A ∩ {i | j < i} := by
  have hb : p.A ∩ {i | j < i} ∈ reals M :=
    inter_mem_reals h p.mem (tail_mem_reals h (j+1))
  have hi : (p.A ∩ {i | j < i}).Infinite := by
    apply (p.inf.sdiff (finite_Iic j)).mono
    intro i e
    exact ⟨e.1,show j < i from lt_of_not_ge e.2⟩
  have hl : ∀ i ∈ insert j p.s, ∀ m ∈ p.A ∩ {i | j < i}, i < m := by
    rintro i (rfl | e) m ⟨hm,hle⟩
    · exact hle
    · exact p.lt _ e _ hm
  refine ⟨⟨insert j p.s,p.fin.insert j,_,hb,hi,hl⟩,?_,rfl,rfl⟩
  refine ⟨subset_insert _ _,?_,inter_subset_left⟩
  rintro i (rfl | e)
  · exact Or.inr hj
  · exact Or.inl e

theorem path_infinite (h : TransitiveZF M) (hg : (site h).GroundGeneric G) :
    (path G).Infinite := by
  intro hf
  obtain ⟨n,hn⟩ := hf.bddAbove
  have test : Definable M (fun v : Env 1 =>
      ∃ s ∈ reals M, ∃ A ∈ reals M,
        ZFSet.pair (real s) (real A) = v 0 ∧ ∃ j ∈ s, n < j) := by
    apply exReal h
    apply exReal h
    have s := ((first M 1).toReal h).weaken
    have A := (first M 2).toReal h
    refine ((s.pair A h).eq (first M 0).weaken.weaken).and ?_
    apply exNat h
    have j := (first M 3).num h
    exact (FilterTest.digit j s.weaken).and
      (((Term.param (nat_mem_model h n)).mem j).congr fun _ _ => nat_mem)
  obtain ⟨D,hD,ed⟩ := test.separate h (site h).inside
  have e (p : Condition M) : (site h).code p ∈ D ↔ ∃ j ∈ p.s, n < j := by
    rw [ed,and_iff_right ((site h).point p)]
    constructor
    · rintro ⟨s,_,A,_,eq,he⟩
      have es : s = p.s := real_inj (ZFSet.pair_inj.mp eq).1
      exact es ▸ he
    · intro he
      exact ⟨p.s,Two.finite_real h p.fin,p.A,p.mem,rfl,he⟩
  have hd : ForcingName.Dense {p | (site h).code p ∈ D} := by
    intro p
    obtain ⟨j,hj,hnj⟩ := p.inf.exists_gt n
    obtain ⟨q,hq,es,_⟩ := extend h p hj
    exact ⟨q,(e q).mpr ⟨j,es.symm ▸ mem_insert _ _,hnj⟩,hq⟩
  obtain ⟨p,hp,hdp⟩ := hg.2 D hD hd
  obtain ⟨j,hj,hnj⟩ := (e p).mp hdp
  exact hnj.not_ge (hn (show j ∈ path G from ⟨p,hp,hj⟩))

theorem generic_real (h : TransitiveZF M) (hg : (site h).GroundGeneric G) :
    path G ∈ reals ((site h).ext G) ∧ (path G).Infinite ∧
      ∀ p ∈ G, p.s ⊆ path G ∧ path G ⊆ p.s ∪ p.A :=
  ⟨path_real h hg,path_infinite h hg,fun _ hp => path_bounds hg.1 hp⟩

/-- A common infinite path witnesses compatibility without being in the ground. -/
theorem compatible (h : TransitiveZF M) {X : Set ℕ} (hi : X.Infinite) {p q : Condition M}
    (hp : p.s ⊆ X ∧ X ⊆ p.s ∪ p.A) (hq : q.s ⊆ X ∧ X ⊆ q.s ∪ q.A) :
    ∃ r, r ≤ p ∧ r ≤ q := by
  have hs := union_subset hp.1 hq.1
  have hf := p.fin.union q.fin
  have ha : (p.A ∩ q.A).Infinite := by
    apply (hi.sdiff hf).mono
    intro i e
    exact ⟨(hp.2 e.1).resolve_left (fun he => e.2 (Or.inl he)),
      (hq.2 e.1).resolve_left (fun he => e.2 (Or.inr he))⟩
  have hl : ∀ i ∈ p.s ∪ q.s, ∀ j ∈ p.A ∩ q.A, i < j := by
    rintro i (e | e) j hj
    · exact p.lt i e j hj.1
    · exact q.lt i e j hj.2
  exact ⟨⟨_,hf,_,inter_mem_reals h p.mem q.mem,ha,hl⟩,
    ⟨subset_union_left,hs.trans hp.2,inter_subset_left⟩,
    ⟨subset_union_right,hs.trans hq.2,inter_subset_right⟩⟩

theorem mem_iff (h : TransitiveZF M) (hg : (site h).GroundGeneric G) (p : Condition M) :
    p ∈ G ↔ p.s ⊆ path G ∧ path G ⊆ p.s ∪ p.A := by
  refine ⟨path_bounds hg.1,?_⟩
  intro hp
  let S := site h
  have test : Definable M (fun v : Env 1 => S.refines (v 0) (S.code p) ∨
      ∀ t ∈ S.carrier, S.refines t (v 0) → ¬S.refines t (S.code p)) := by
    apply (S.test (first M 0) (Term.param (S.internal h p))).or
    apply Tower.ball h (Term.param S.inside)
    exact (S.test (first M 1) (first M 0).weaken).imp
      (S.test (first M 1) (Term.param (S.internal h p))).neg
  obtain ⟨D,hD,ed⟩ := test.separate h S.inside
  have he (q : Condition M) : S.code q ∈ D ↔ q ≤ p ∨ ∀ r ≤ q, ¬r ≤ p := by
    rw [ed,and_iff_right (S.point q),S.law]
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · intro e r hr he
      exact e _ (S.point r) ((S.law _ _).mpr hr) ((S.law _ _).mpr he)
    · intro e t ht
      obtain ⟨r,rfl⟩ := (S.elements _).mp ht
      rw [S.law,S.law]
      exact e r
  have hd : ForcingName.Dense {q | S.code q ∈ D} := by
    intro q
    by_cases ec : ∃ r ≤ q, r ≤ p
    · obtain ⟨r,hr,hrp⟩ := ec
      exact ⟨r,(he r).mpr (Or.inl hrp),hr⟩
    · exact ⟨q,(he q).mpr (Or.inr fun r hr e => ec ⟨r,hr,e⟩),le_refl q⟩
  obtain ⟨q,hq,hqd⟩ := hg.2 D hD hd
  obtain ⟨r,hrp,hrq⟩ := compatible h (path_infinite h hg) hp (path_bounds hg.1 hq)
  exact hg.1.upward hq (((he q).mp hqd).resolve_right fun e => e r hrq hrp)

end Idempotent_Ultrafilters.Universe.Mathias
