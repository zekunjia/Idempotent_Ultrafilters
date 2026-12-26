module

public import Idempotent_Ultrafilters.RawDecisions
public import Idempotent_Ultrafilters.UniverseSequence

/-!
# Simultaneous decisions for a name for a sequence

Reading one graph entry requires no assumption about the interpretation
of the other entries. Once the name evaluates to a sequence into a
ground set, a single condition in the generic filter ensures density
and uniqueness of decisions at every index. The construction needs
neither countable closure nor a ground enumeration of the range.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)
  {u W z : V} {n : ℕ} {p q : P} {G : Set P} {g : ℕ → V}

def DecidesAt (u W : V) (n : ℕ) (p : P) (z : V) :=
  z ∈ W ∧ S.memberAt (S.code p) (S.standard (ZFSet.pair (nat n) z)) u

theorem decision_table (h : TransitiveZF M) (hu : u ∈ M) (hw : W ∈ M) :
    ∃ D ∈ M, ∀ n p z, ZFSet.pair (nat n) (ZFSet.pair (S.code p) z) ∈ D ↔
      S.DecidesAt u W n p z := by
  obtain ⟨B,hb,eb⟩ := cross_mem h S.inside hw
  let R (i a : V) := ∃ c ∈ S.carrier, ∃ x ∈ W, ZFSet.pair c x = a ∧
    S.memberAt c (S.standard (ZFSet.pair i x)) u
  have hr : Definable M (fun v : Env 2 => R (v 0) (v 1)) := by
    unfold R
    apply Tower.bex h (Term.param S.inside)
    apply Tower.bex h (Term.param hw)
    have c := (first M 2).weaken
    have x := first M 3
    exact ((c.pair x h).eq (first M 0).weaken.weaken.weaken).and
      (S.memberAt_def h c (S.standard_term h ((first M 1).weaken.weaken.pair x h))
        (Term.param hu))
  obtain ⟨D,hd,ed⟩ := relation_set h h.infinity hb hr
  refine ⟨D,hd,fun n p z => ?_⟩
  rw [ed]
  constructor
  · rintro ⟨i,_,a,_,⟨c,_,x,hx,e,hf⟩,eq⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact ⟨hx,hf⟩
  · rintro ⟨hz,hf⟩
    exact ⟨_,nat_mem_omega n,_,(eb _).mpr ⟨_,S.point p,_,hz,rfl⟩,
      ⟨_,S.point p,_,hz,rfl,hf⟩,rfl⟩

theorem decidesAt_mono (le : q ≤ p) (d : S.DecidesAt u W n p z) :
    S.DecidesAt u W n q z := by
  refine ⟨d.1,fun r hr ref => d.2 r hr ?_⟩
  obtain ⟨r,rfl⟩ := (S.elements _).mp hr
  exact (S.law _ _).mpr (((S.law _ _).mp ref).trans le)

theorem decidesAt_truth (h : TransitiveZF M) (hu : u ∈ M) (hw : W ∈ M)
    (hg : S.GroundGeneric G) (n : ℕ) (hz : z ∈ W) :
    ZFSet.pair (nat n) z ∈ S.value G u ↔ ∃ p ∈ G, S.DecidesAt u W n p z := by
  have ha := S.standard_mem h (ordered_mem h (nat_mem_model h n) (h.transitive hw hz))
  have ht := S.atomic_mem_truth hg.1 (S.meets h hg) ha hu
  rw [S.standard_value hg.1.inhabited] at ht
  exact ht.trans (exists_congr fun p => and_congr_right fun _ =>
    (S.member_iff h ha hu p).symm.trans (and_iff_right hz).symm)

theorem sequence_truth (h : TransitiveZF M) (hu : u ∈ M) (hw : W ∈ M)
    (hg : S.GroundGeneric G) (he : S.value G u = omegaGraph g) (n : ℕ) (hz : z ∈ W) :
    g n = z ↔ ∃ p ∈ G, S.DecidesAt u W n p z := by
  rw [← S.decidesAt_truth h hu hw hg n hz,he,pair_mem_omegaGraph]

/-- An internal test holding at every condition of the actual filter. -/
private def Readable (D W c : V) :=
  ∀ i ∈ ZFSet.omega,
    (∃ b ∈ S.carrier, S.refines b c ∧ ∃ x ∈ W, ZFSet.pair i (ZFSet.pair b x) ∈ D) ∧
    ∀ x ∈ W, ∀ y ∈ W, ZFSet.pair i (ZFSet.pair c x) ∈ D →
      ZFSet.pair i (ZFSet.pair c y) ∈ D → x = y

private theorem readable_def (h : TransitiveZF M) {D : V} (hd : D ∈ M) (hw : W ∈ M) :
    Definable M (fun v : Env 1 => S.Readable D W (v 0)) := by
  unfold Readable
  apply Tower.ball h (Term.param h.infinity)
  have i := first M 1
  have c := (first M 0).weaken
  apply Definable.and
  · apply Tower.bex h (Term.param S.inside)
    have b := first M 2
    apply (S.test b c.weaken).and
    apply Tower.bex h (Term.param hw)
    exact (Term.param hd).relation i.weaken.weaken (b.weaken.pair (first M 3) h) h
  · apply Tower.ball h (Term.param hw)
    apply Tower.ball h (Term.param hw)
    have x := (first M 2).weaken
    have y := first M 3
    exact ((Term.param hd).relation i.weaken.weaken (c.weaken.weaken.pair x h) h).imp
      (((Term.param hd).relation i.weaken.weaken (c.weaken.weaken.pair y h) h).imp (x.eq y))

theorem eventually_forced (h : TransitiveZF M) (hg : S.GroundGeneric G)
    {R : V → Prop} (hr : Definable M (fun v : Env 1 => R (v 0)))
    (hall : ∀ p ∈ G, R (S.code p)) : ∃ p ∈ G, ∀ q ≤ p, R (S.code q) := by
  have bad := S.coded_of_def h (f := fun p => ¬R (S.code p)) (R := fun z => ¬R z)
    hr.neg (fun _ => Iff.rfl)
  obtain ⟨C,hc,ec⟩ := S.coded_or h bad (S.coded_avoid h bad)
  have dense : Dense {p | S.code p ∈ C} := by
    intro p
    by_cases e : ∃ q ≤ p, ¬R (S.code q)
    · obtain ⟨q,le,hq⟩ := e
      exact ⟨q,(ec q).mp (Or.inl hq),le⟩
    · exact ⟨p,(ec p).mp (Or.inr fun q le hq => e ⟨q,le,hq⟩),le_rfl⟩
  obtain ⟨p,hp,hp'⟩ := hg.2 _ hc dense
  have e := ((ec p).mpr hp').resolve_left (not_not.mpr (hall p hp))
  exact ⟨p,hp,fun q le => not_not.mp (e q le)⟩

theorem sequence_decisions (h : TransitiveZF M) (hu : u ∈ M) (hw : W ∈ M)
    (hg : S.GroundGeneric G) (he : S.value G u = omegaGraph g) (hwg : ∀ n, g n ∈ W) :
    ∃ p ∈ G, (∀ n q, q ≤ p → ∃ r ≤ q, ∃ z, S.DecidesAt u W n r z) ∧
      (∀ n q, q ≤ p → ∀ x y, S.DecidesAt u W n q x → S.DecidesAt u W n q y → x = y) := by
  obtain ⟨D,hd,ed⟩ := S.decision_table h hu hw
  have all : ∀ p ∈ G, S.Readable D W (S.code p) := by
    intro p hp i hi
    obtain ⟨n,rfl⟩ := mem_omega.mp hi
    constructor
    · obtain ⟨q,hq,d⟩ := (S.sequence_truth h hu hw hg he n (hwg n)).mp rfl
      obtain ⟨r,_,rp,rq⟩ := hg.1.common hp hq
      exact ⟨_,S.point r,(S.law _ _).mpr rp,_,hwg n,(ed n r _).mpr (S.decidesAt_mono rq d)⟩
    · intro x hx y hy dx dy
      have ex := (S.sequence_truth h hu hw hg he n hx).mpr ⟨p,hp,(ed n p _).mp dx⟩
      exact ex.symm.trans ((S.sequence_truth h hu hw hg he n hy).mpr ⟨p,hp,(ed n p _).mp dy⟩)
  obtain ⟨p,hp,e⟩ := S.eventually_forced h hg (R := S.Readable D W) (S.readable_def h hd hw) all
  refine ⟨p,hp,?_,?_⟩
  · intro n q le
    obtain ⟨c,hc,ref,z,_,hz⟩ := (e q le _ (nat_mem_omega n)).1
    obtain ⟨r,rfl⟩ := (S.elements _).mp hc
    exact ⟨r,(S.law _ _).mp ref,z,(ed n r z).mp hz⟩
  · intro n q le x y dx dy
    exact (e q le _ (nat_mem_omega n)).2 x dx.1 y dy.1
      ((ed n q x).mpr dx) ((ed n q y).mpr dy)

end Idempotent_Ultrafilters.Universe.Site
