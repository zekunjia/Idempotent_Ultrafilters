module

public import Idempotent_Ultrafilters.UniformBoard
public import Idempotent_Ultrafilters.RawClosedReals
public import Idempotent_Ultrafilters.RawProductExt

/-!
# Ground books of dense sets and bit decisions

The dense book tests genericity using only subsets of the site carrier.
For a name the bit book records the positive decisions of its numerical
trace. Generic filters agreeing locally with the prescribed real must
read the real itself, since each bit is decided on some member.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Board

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)
  {B U u : V}

theorem dense_book (h : TransitiveZF M) :
    ∃ B ∈ M, ∀ d, d ∈ B ↔ d ∈ M ∧ d ⊆ S.carrier ∧ Dense {p | S.code p ∈ d} := by
  obtain ⟨A,ha,ea⟩ := h.power _ S.inside
  have test : Definable M (fun v : Env 1 => ∀ x ∈ S.carrier, ∃ y ∈ S.carrier,
      y ∈ v 0 ∧ S.refines y x) := by
    apply Tower.ball h (Term.param S.inside)
    apply Tower.bex h (Term.param S.inside)
    exact ((first M 2).mem (first M 0).weaken.weaken).and (S.test (first M 2) (first M 1).weaken)
  obtain ⟨D,hd,ed⟩ := test.separate h ha
  refine ⟨D,hd,fun d => ?_⟩
  rw [ed,ea,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro t p
    obtain ⟨y,hy,yd,yp⟩ := t _ (S.point p)
    obtain ⟨q,rfl⟩ := (S.elements _).mp hy
    exact ⟨q,yd,(S.law _ _).mp yp⟩
  · intro den x hx
    obtain ⟨p,rfl⟩ := (S.elements _).mp hx
    obtain ⟨q,hq,qp⟩ := den p
    exact ⟨_,S.point q,hq,(S.law _ _).mpr qp⟩

theorem real_book (h : TransitiveZF M) (hu : u ∈ M) :
    ∃ U ∈ M, (∀ z ∈ U, ∃ r ∈ S.carrier, ∃ i ∈ ZFSet.omega, ZFSet.pair r i = z) ∧
      ∀ p i, ZFSet.pair (S.code p) (nat i) ∈ U ↔ (S.bitTest u i).forces p := by
  obtain ⟨R,hr,er⟩ := relation_set h S.inside h.infinity
    (R := fun r i => S.memberAt r (S.standard i) u)
    (S.memberAt_def h (first M 1) (S.standard_term h (first M 0).weaken) (Term.param hu))
  refine ⟨R,hr,?_,?_⟩
  · intro z hz
    obtain ⟨r,hx,i,hi,_,eq⟩ := (er _).mp hz
    exact ⟨r,hx,i,hi,eq⟩
  · intro p i
    rw [er,← S.bit_forces h hu]
    constructor
    · rintro ⟨_,_,_,_,e,ep⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp ep
      exact e
    · intro e
      exact ⟨_,S.point p,_,nat_mem_omega i,e,rfl⟩

theorem covers_iff (h : TransitiveZF M) (ord : ∀ p q, p ≤ q ↔ S.code q ⊆ S.code p)
    (hb : ∀ d, d ∈ B ↔ d ∈ M ∧ d ⊆ S.carrier ∧ Dense {p | S.code p ∈ d})
    (p : P) (H : V) :
    Covers S.carrier B (S.code p) H ↔
      ∃ F, S.GroundGeneric F ∧ p ∈ F ∧ S.labels F = H := by
  constructor
  · rintro ⟨sub,hp,up,meet,hit⟩
    let F := {r | S.code r ∈ H}
    have filter : IsFilter F := by
      refine ⟨⟨p,hp⟩,?_,?_⟩
      · intro r s hr rs
        exact up _ hr _ (S.point s) ((ord _ _).mp rs)
      · intro r s hr hs
        obtain ⟨t,ht,tr,ts⟩ := meet _ hr _ hs
        obtain ⟨q,rfl⟩ := (S.elements _).mp (sub ht)
        exact ⟨q,ht,(ord _ _).mpr tr,(ord _ _).mpr ts⟩
    refine ⟨F,⟨filter,?_⟩,hp,?_⟩
    · intro d hd den
      obtain ⟨C,hc,ec⟩ := ((first M 0).mem (Term.param hd)).separate h S.inside
      have sc : C ⊆ S.carrier := fun _ hz => ((ec _).mp hz).1
      have dc : Dense {p | S.code p ∈ C} := by
        intro r
        obtain ⟨q,hq,qr⟩ := den r
        exact ⟨q,(ec _).mpr ⟨S.point q,hq⟩,qr⟩
      obtain ⟨t,ht,htc⟩ := hit C ((hb C).mpr ⟨hc,sc,dc⟩)
      obtain ⟨q,rfl⟩ := (S.elements _).mp (sub ht)
      exact ⟨q,ht,((ec _).mp htc).2⟩
    · apply ZFSet.ext
      intro z
      constructor
      · intro hz
        obtain ⟨r,rfl⟩ := ZFSet.mem_range.mp hz
        exact r.property
      · intro hz
        obtain ⟨r,rfl⟩ := (S.elements _).mp (sub hz)
        exact S.code_mem_labels (show r ∈ F from hz)
  · rintro ⟨F,hg,hp,rfl⟩
    refine ⟨S.labels_sub F,S.code_mem_labels hp,?_,?_,?_⟩
    · intro x hx y hy yx
      obtain ⟨⟨r,hr⟩,rfl⟩ := ZFSet.mem_range.mp hx
      obtain ⟨s,rfl⟩ := (S.elements _).mp hy
      exact S.code_mem_labels (hg.1.upward hr ((ord _ _).mpr yx))
    · intro x hx y hy
      obtain ⟨⟨r,hr⟩,rfl⟩ := ZFSet.mem_range.mp hx
      obtain ⟨⟨s,hs⟩,rfl⟩ := ZFSet.mem_range.mp hy
      obtain ⟨t,ht,tr,ts⟩ := hg.1.common hr hs
      exact ⟨_,S.code_mem_labels ht,(ord _ _).mp tr,(ord _ _).mp ts⟩
    · intro d hd
      obtain ⟨hm,_,den⟩ := (hb d).mp hd
      obtain ⟨r,hr,he⟩ := hg.2 d hm den
      exact ⟨_,S.code_mem_labels hr,he⟩

theorem read_iff (h : TransitiveZF M) (hu : u ∈ M)
    (hu' : ∀ p i, ZFSet.pair (S.code p) (nat i) ∈ U ↔ (S.bitTest u i).forces p)
    {F : Set P} (hg : S.GroundGeneric F) {X : Set ℕ} :
    Reads U (S.labels F) (real X) ↔ ∀ i, (i ∈ X ↔ nat i ∈ S.value F u) := by
  have read (i : ℕ) : (∃ r ∈ S.labels F, ZFSet.pair r (nat i) ∈ U) ↔
      nat i ∈ S.value F u := by
    have t := S.atomic_mem_truth hg.1 (S.meets h hg) (S.standard_mem h (nat_mem_model h i)) hu
    rw [S.standard_value hg.1.inhabited] at t
    rw [t]
    constructor
    · rintro ⟨r,hr,e⟩
      obtain ⟨⟨p,hp⟩,rfl⟩ := ZFSet.mem_range.mp hr
      exact ⟨p,hp,(hu' p i).mp e⟩
    · rintro ⟨p,hp,e⟩
      exact ⟨_,S.code_mem_labels hp,(hu' p i).mpr e⟩
  constructor
  · intro hX i
    exact mem_real.symm.trans ((hX _ (nat_mem_omega i)).trans (read i))
  · intro hX z hz
    obtain ⟨i,rfl⟩ := mem_omega.mp hz
    exact mem_real.trans ((hX i).trans (read i).symm)

private theorem decide_bit (h : TransitiveZF M) (hu : u ∈ M)
    {F : Set P} (hg : S.GroundGeneric F) (i : ℕ) :
    ∃ p ∈ F, S.Decided u i (S.code p) := by
  have test : Definable M (fun v : Env 1 => S.Decided u i (v 0)) := by
    have y := S.standard_mem h (nat_mem_model h i)
    apply (S.memberAt_def h (first M 0) (Term.param y) (Term.param hu)).or
    apply Tower.ball h (Term.param S.inside)
    exact (S.test (first M 1) (first M 0).weaken).imp
      (S.memberAt_def h (first M 1) (Term.param y) (Term.param hu)).neg
  obtain ⟨D,hd,ed⟩ := test.separate h S.inside
  have den : Dense {p | S.code p ∈ D} := by
    intro p
    by_cases he : ∃ q ≤ p, (S.bitTest u i).forces q
    · obtain ⟨q,hq,hf⟩ := he
      exact ⟨q,(ed _).mpr ⟨S.point q,(S.decided_iff h hu i q).mpr (Or.inl hf)⟩,hq⟩
    exact ⟨p,(ed _).mpr ⟨S.point p,(S.decided_iff h hu i p).mpr
      (Or.inr fun q hq e => he ⟨q,hq,e⟩)⟩,le_rfl⟩
  obtain ⟨p,hp,he⟩ := hg.2 D hd den
  exact ⟨p,hp,((ed _).mp he).2⟩

theorem closed_book (h : TransitiveZF M) (ord : ∀ p q, p ≤ q ↔ S.code q ⊆ S.code p)
    (hb : ∀ d, d ∈ B ↔ d ∈ M ∧ d ⊆ S.carrier ∧ Dense {p | S.code p ∈ d})
    (hu : u ∈ M) (hu' : ∀ p i, ZFSet.pair (S.code p) (nat i) ∈ U ↔ (S.bitTest u i).forces p)
    (p : P) (N : Set V) : Closed N S.carrier B (S.code p) U := by
  intro X _ sub H _ hh near
  obtain ⟨Y,rfl⟩ := subset_omega_iff.mp sub
  obtain ⟨F,hg,_,rfl⟩ := (covers_iff S h ord hb p H).mp hh
  apply (read_iff S h hu hu' hg).mpr
  intro i
  obtain ⟨q,hq,dec⟩ := decide_bit S h hu hg i
  obtain ⟨J,_,hj,r,hqj⟩ := near _ (S.code_mem_labels hq)
  obtain ⟨E,he,_,rfl⟩ := (covers_iff S h ord hb p J).mp hj
  have hqe : q ∈ E := by
    obtain ⟨⟨t,ht⟩,eq⟩ := ZFSet.mem_range.mp hqj
    exact (show t = q from S.inj eq) ▸ ht
  exact ((read_iff S h hu hu' he).mp r i).trans
    ((S.bit_value h he hu hqe dec).trans (S.bit_value h hg hu hq dec).symm)

end Idempotent_Ultrafilters.Universe.Board
