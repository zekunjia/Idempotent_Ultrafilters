module

public import Idempotent_Ultrafilters.RawQuotientHit
public import Idempotent_Ultrafilters.SampleNames

/-!
# Decisions of ground events along a generic filter

Both signs persist under refinement. Positive decisions are hits in
the downward saturation of an event, and negative decisions exclude
the saturation on every refinement.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {B : Set V} {I : Type} [Preorder I] (S : Site B I)

def Downward (T : V) := ∀ {p q : I}, q ≤ p → S.code p ∈ T → S.code q ∈ T

def region (P a : V) := ZFSet.sep (fun z => ZFSet.pair z a ∈ P) S.carrier

theorem region_mem (h : TransitiveZF B) {P a : V} (hp : P ∈ B) (ha : a ∈ B) :
    S.region P a ∈ B := by
  have test := (Term.param hp).relation (first B 0) (Term.param ha) h
  obtain ⟨U,hu,eu⟩ := test.separate h S.inside
  have eq : S.region P a = U := by
    apply ZFSet.ext
    intro z
    rw [region,ZFSet.mem_sep,eu]
  rwa [eq]

@[simp] theorem code_region (P a : V) (p : I) :
    S.code p ∈ S.region P a ↔ ZFSet.pair (S.code p) a ∈ P := by
  rw [region,ZFSet.mem_sep,and_iff_right (S.point p)]

def down (T : V) := ZFSet.sep
  (fun u => ∃ v ∈ S.carrier, S.refines u v ∧ v ∈ T) S.carrier

theorem down_mem (h : TransitiveZF B) {T : V} (ht : T ∈ B) : S.down T ∈ B := by
  have test : Definable B (fun x : Env 1 =>
      ∃ v ∈ S.carrier, S.refines (x 0) v ∧ v ∈ T) := by
    apply Tower.bex h (Term.param S.inside)
    exact (S.test (first B 0).weaken (first B 1)).and ((first B 1).mem (Term.param ht))
  obtain ⟨U,hu,eu⟩ := test.separate h S.inside
  have eq : S.down T = U := by
    apply ZFSet.ext
    intro z
    rw [down,ZFSet.mem_sep,eu]
  rwa [eq]

theorem code_down (T : V) (p : I) :
    S.code p ∈ S.down T ↔ ∃ q : I, p ≤ q ∧ S.code q ∈ T := by
  rw [down,ZFSet.mem_sep,and_iff_right (S.point p)]
  constructor
  · rintro ⟨v,hv,e,t⟩
    obtain ⟨q,rfl⟩ := (S.elements _).mp hv
    exact ⟨q,(S.law _ _).mp e,t⟩
  · rintro ⟨q,e,t⟩
    exact ⟨_,S.point q,(S.law _ _).mpr e,t⟩

theorem down_closed (T : V) : S.Downward (S.down T) := by
  intro p q qp e
  obtain ⟨r,pr,t⟩ := (S.code_down T p).mp e
  exact (S.code_down T q).mpr ⟨r,qp.trans pr,t⟩

theorem hit_down {G : Set I} (hg : IsFilter G) (T : V) :
    (∃ p ∈ G, S.code p ∈ S.down T) ↔ ∃ p ∈ G, S.code p ∈ T := by
  constructor
  · rintro ⟨p,hp,e⟩
    obtain ⟨q,pq,t⟩ := (S.code_down T p).mp e
    exact ⟨q,hg.upward hp pq,t⟩
  · rintro ⟨p,hp,t⟩
    exact ⟨p,hp,(S.code_down T p).mpr ⟨p,le_rfl,t⟩⟩

def Says (T : V) (p : I) : Bool → Prop
  | true => S.code p ∈ S.down T
  | false => ∀ q : I, q ≤ p → S.code q ∉ S.down T

theorem says_mono {T : V} {p q : I} {b : Bool} (qp : q ≤ p) (e : S.Says T p b) :
    S.Says T q b := by
  cases b with
  | true => exact S.down_closed T qp e
  | false => exact fun r rq => e r (rq.trans qp)

variable {S} {G : Set I} {T : V}

theorem GroundGeneric.says_total (hg : S.GroundGeneric G) (h : TransitiveZF B) (ht : T ∈ B) :
    ∃ b, ∃ p ∈ G, S.Says T p b := by
  by_cases e : ∃ p ∈ G, S.code p ∈ S.down T
  · exact ⟨true,e⟩
  refine ⟨false,?_⟩
  by_contra hn
  apply e
  apply S.hit_of_refinable h hg (F := fun x => x ∈ S.down T)
    ((first B 0).mem (Term.param (S.down_mem h ht)))
  intro p hp
  by_contra no
  exact hn ⟨p,hp,fun q qp t => no ⟨q,qp,t⟩⟩

theorem GroundGeneric.says_iff (hg : S.GroundGeneric G) (h : TransitiveZF B)
    (ht : T ∈ B) (b : Bool) :
    (∃ p ∈ G, S.Says T p b) ↔ ((∃ q ∈ G, S.code q ∈ T) ↔ b = true) := by
  rw [← S.hit_down hg.1]
  cases b with
  | true => simp only [Says,iff_true]
  | false =>
    simp only [Bool.false_eq_true,iff_false]
    constructor
    · rintro ⟨p,hp,e⟩ ⟨q,hq,t⟩
      obtain ⟨r,_,rp,rq⟩ := hg.1.common hp hq
      exact e r rp (S.down_closed T rq t)
    · intro hn
      obtain ⟨_|_,e⟩ := hg.says_total h ht
      · exact e
      · exact (hn e).elim

theorem GroundGeneric.says_region (hg : S.GroundGeneric G) (h : TransitiveZF B)
    {P a : V} (hp : P ∈ B) (ha : a ∈ B) (b : Bool) :
    (∃ p ∈ G, S.Says (S.region P a) p b) ↔
      (SampleNames.Hit S G P a ↔ b = true) := by
  simp only [hg.says_iff h (S.region_mem h hp ha),code_region,SampleNames.Hit]

end Idempotent_Ultrafilters.Universe.Site
