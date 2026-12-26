module

public import Idempotent_Ultrafilters.RawCert
public import Idempotent_Ultrafilters.RawGather

/-!
# Power sets in the extension

For a name a, restrict attention to ground relations on condition codes
and possible children of a. Retain relations in which each edge forces
its target to belong to a. These always evaluate to subsets. Conversely
any represented subset has such a presentation: label each possible
child by every condition forcing membership in both names. The atomic
truth lemma and directedness suffice to recover its value.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

/-- The atomic instance of the catalogue truth lemma at two raw names. -/
theorem atomic_mem_truth {G : Set P} (hg : IsFilter G)
    (hm : Meets G (Formula.catalogue S.names)) {a b : V} (ha : a ∈ M) (hb : b ∈ M) :
    S.value G a ∈ S.value G b ↔
      ∃ p ∈ G, ((S.unpack a).membership (S.unpack b)).forces p := by
  let e : Fin 2 → Name P := Fin.cons (S.unpack a) (fun _ : Fin 1 => S.unpack b)
  have he : ∀ i, e i ∈ S.names := by
    intro i
    cases i using Fin.cases
    · exact ⟨a,ha,rfl⟩
    · exact ⟨b,hb,rfl⟩
  apply Name.membership_truth hg
  simpa only [Formula.compile,e,Fin.cons_zero,Fin.cons_succ] using
    (Formula.catalogue_meets (φ := .mem 0 (Fin.succ 0)) hm he)

private def Admissible (a C : V) :=
  ∀ p ∈ S.carrier, ∀ z ∈ subs a, ZFSet.pair p z ∈ C → S.memberAt p z a

private theorem admissible_def (h : TransitiveZF M) {a : V} (ha : a ∈ M) :
    Definable M (fun e : Env 1 => S.Admissible a (e 0)) := by
  unfold Admissible
  apply Tower.ball h (Term.param S.inside)
  apply Tower.ball h (Term.param (h.unions _ (h.unions _ ha)))
  let p := (first M 1).weaken
  let z := first M 2
  exact ((first M 0).weaken.weaken.relation p z h).imp (S.memberAt_def h p z (Term.param ha))

theorem power (h : TransitiveZF M)
    (hat : ∀ (p : P) x, x ∈ M → ∀ y ∈ M, S.memberAt (S.code p) x y ↔
      ((S.unpack x).membership (S.unpack y)).forces p)
    {G : Set P} (hg : IsFilter G) (hm : Meets G (Formula.catalogue S.names)) :
    ∀ x ∈ S.ext G, ∃ t ∈ S.ext G, ∀ y, y ∈ t ↔ y ∈ S.ext G ∧ y ⊆ x := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := (S.mem_ext G _).mp hx
  have hs : subs a ∈ M := h.unions _ (h.unions _ ha)
  obtain ⟨D,hD,hcross⟩ := cross_mem h S.inside hs
  obtain ⟨B,hB,hpow⟩ := h.power _ hD
  obtain ⟨A,hA,hgood⟩ := (S.admissible_def h ha).separate h hB
  obtain ⟨T,hT,hpairs⟩ := cross_mem h S.inside hA
  refine ⟨S.value G T,(S.mem_ext _ _).mpr ⟨T,hT,rfl⟩,fun y => ?_⟩
  rw [S.mem_value]
  constructor
  · rintro ⟨p,_,C,he,rfl⟩
    obtain ⟨_,_,_,hca,eq⟩ := (hpairs _).mp he
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    obtain ⟨hcb,hc⟩ := (hgood _).mp hca
    obtain ⟨hcM,hsub⟩ := (hpow _).mp hcb
    refine ⟨(S.mem_ext _ _).mpr ⟨_,hcM,rfl⟩,?_⟩
    intro u hu
    obtain ⟨q,hq,z,hz,rfl⟩ := (S.mem_value _ _ _).mp hu
    obtain ⟨_,_,_,hzs,eq⟩ := (hcross _).mp (hsub hz)
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    have hzm := h.transitive hs hzs
    exact (S.atomic_mem_truth hg hm hzm ha).mpr
      ⟨q,hq,(hat q _ hzm _ ha).mp (hc _ (S.point q) _ hzs hz)⟩
  · rintro ⟨hy,hsub⟩
    obtain ⟨b,hb,rfl⟩ := (S.mem_ext G _).mp hy
    let R (p z : V) := S.memberAt p z a ∧ S.memberAt p z b
    have hr : Definable M (fun e : Env 2 => R (e 0) (e 1)) :=
      (S.memberAt_def h (first M 1) (first M 0).weaken (Term.param ha)).and
        (S.memberAt_def h (first M 1) (first M 0).weaken (Term.param hb))
    obtain ⟨C,hC,he⟩ := relation_set h S.inside hs hr
    have hcd : C ⊆ D := by
      intro u hu
      obtain ⟨p,hp,z,hz,_,rfl⟩ := (he _).mp hu
      exact (hcross _).mpr ⟨p,hp,z,hz,rfl⟩
    have edge (p z : V) (e : ZFSet.pair p z ∈ C) : z ∈ subs a ∧ R p z := by
      obtain ⟨_,_,_,hz,hr',eq⟩ := (he _).mp e
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
      exact ⟨hz,hr'⟩
    have hcA : C ∈ A := (hgood _).mpr ⟨(hpow _).mpr ⟨hC,hcd⟩,
      fun p _ z _ e => (edge p z e).2.1⟩
    obtain ⟨p,hp⟩ := hg.inhabited
    refine ⟨p,hp,C,(hpairs _).mpr ⟨_,S.point p,_,hcA,rfl⟩,ZFSet.ext fun u => ?_⟩
    rw [S.mem_value G C]
    constructor
    · rintro ⟨q,hq,z,ez,rfl⟩
      obtain ⟨hz,_,hf⟩ := edge _ _ ez
      have hzm := h.transitive hs hz
      exact (S.atomic_mem_truth hg hm hzm hb).mpr ⟨q,hq,(hat q _ hzm _ hb).mp hf⟩
    · intro hu
      have hua := hsub hu
      obtain ⟨_,_,z,ez,rfl⟩ := (S.mem_value G a _).mp hua
      have hz := child_inside h ha ez
      obtain ⟨q,hq,hqa⟩ := (S.atomic_mem_truth hg hm hz ha).mp (hsub hu)
      obtain ⟨r,hrr,hrb⟩ := (S.atomic_mem_truth hg hm hz hb).mp hu
      obtain ⟨t,ht,htq,htr⟩ := hg.common hq hrr
      have hta := ((S.unpack z).membership (S.unpack a)).stronger htq hqa
      have htb := ((S.unpack z).membership (S.unpack b)).stronger htr hrb
      exact ⟨t,ht,z,(he _).mpr ⟨_,S.point t,z,child ez,
        ⟨(hat t _ hz _ ha).mpr hta,(hat t _ hz _ hb).mpr htb⟩,rfl⟩,rfl⟩

end Idempotent_Ultrafilters.Universe.Site
