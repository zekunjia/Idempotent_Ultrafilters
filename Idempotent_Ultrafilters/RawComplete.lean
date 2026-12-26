module

public import Idempotent_Ultrafilters.RawStepMap
public import Idempotent_Ultrafilters.RawConstant

/-! # Assembling a bounded internal comparison -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

theorem comparison_set (h : TransitiveZF M) {A : V} (ha : A ∈ M) :
    ∃ t ∈ M, ∀ p x y, encoded t p x y ↔
      p ∈ S.carrier ∧ x ∈ A ∧ y ∈ A ∧ S.step S.certified p x y := by
  obtain ⟨B,hb,eb⟩ := cross_mem h ha ha
  obtain ⟨C,hc,ec⟩ := cross_mem h S.inside hb
  have d : Definable M fun v : Env 1 =>
      ∃ p ∈ S.carrier, ∃ x ∈ A, ∃ y ∈ A,
        ZFSet.pair p (ZFSet.pair x y) = v 0 ∧ S.step S.certified p x y := by
    apply Tower.bex h (Term.param S.inside)
    apply Tower.bex h (Term.param ha)
    apply Tower.bex h (Term.param ha)
    have p := (first M 1).weaken.weaken
    have x := (first M 2).weaken
    have y := first M 3
    exact ((p.pair (x.pair y h) h).eq (first M 0).weaken.weaken.weaken).and
      (S.step_cert_def h p x y)
  obtain ⟨t,ht,he⟩ := d.separate h hc
  refine ⟨t,ht,fun p x y => ?_⟩
  rw [encoded,he]
  constructor
  · rintro ⟨_,a,hp,b,hx,c,hy,e,hst⟩
    simp only [ZFSet.pair_inj] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact ⟨hp,hx,hy,hst⟩
  · rintro ⟨hp,hx,hy,hst⟩
    exact ⟨(ec _).mpr ⟨p,hp,_,(eb _).mpr ⟨x,hx,y,hy,rfl⟩,rfl⟩,p,hp,x,hx,y,hy,rfl,hst⟩

theorem close (h : TransitiveZF M) {p x y : V} (hp : p ∈ S.carrier)
    (hx : x ∈ M) (hy : y ∈ M) (hs : S.step S.certified p x y) : S.certified p x y := by
  obtain ⟨A,ha,hxa,hya,htr⟩ := transitive_container h hx hy
  obtain ⟨t,ht,e⟩ := S.comparison_set h ha
  have down {b a u} (hb : b ∈ A) (hu : ZFSet.pair a u ∈ b) : u ∈ A :=
    htr _ (htr _ (htr _ hb _ hu) _ (ZFSet.mem_pair.mpr (Or.inr rfl))) _
      (ZFSet.mem_pair.mpr (Or.inr rfl))
  refine ⟨t,ht,?_,(e _ _ _).mpr ⟨hp,hxa,hya,hs⟩⟩
  intro c _ b hb d hd het
  obtain ⟨_,hc,hf,hg⟩ := (e _ _ _).mp het
  apply S.map_step hg
  intro r hr a f u v eu ev hu
  exact (e _ _ _).mpr ⟨hr,down hc eu,down hf ev,
    S.step_of_certified hr (child_inside h hb eu) (child_inside h hd ev) hu⟩

theorem complete (h : TransitiveZF M) {x y : V} (hx : x ∈ M) (hy : y ∈ M) (p : P) :
    S.equal p x y → S.certified (S.code p) x y := by
  induction x using wf.induction generalizing y p with
  | h x ih =>
    intro he
    obtain ⟨f,g⟩ := (S.equal_iff _ _ _).mp he
    apply S.close h (S.point p) hx hy
    constructor
    · apply (S.match_iff h hx hy _ p).mpr
      intro i q hq hi
      obtain ⟨r,hr,j,hj,hij⟩ := f i q hq hi
      exact ⟨r,hr,j,hj,ih _ (S.descending i) (child_inside h hx (S.edge i))
        (child_inside h hy (S.edge j)) r hij⟩
    · apply (S.match_iff h hy hx _ p).mpr
      intro j q hq hj
      obtain ⟨r,hr,i,hi,hij⟩ := g j q hq hj
      exact ⟨r,hr,i,hi,ih _ (S.descending i) (child_inside h hx (S.edge i))
        (child_inside h hy (S.edge j)) r hij⟩

theorem member_iff (h : TransitiveZF M) {x y : V} (hx : x ∈ M) (hy : y ∈ M) (p : P) :
    S.memberAt (S.code p) x y ↔ ((S.unpack x).membership (S.unpack y)).forces p := by
  rw [S.unpack_eq y,Name.forces_member]
  constructor
  · intro hs q hq
    obtain ⟨r,hr,hrq,b,hb,hrb,v,hv,ev,he⟩ := hs _ (S.point q) ((S.law _ _).mpr hq)
    obtain ⟨r,rfl⟩ := (S.elements _).mp hr
    obtain ⟨b,rfl⟩ := (S.elements _).mp hb
    obtain ⟨j,rfl,rfl⟩ := S.get ev
    exact ⟨r,(S.law _ _).mp hrq,j,(S.law _ _).mp hrb,S.sound h hx hv r he⟩
  · intro hs q hq hp
    obtain ⟨q,rfl⟩ := (S.elements _).mp hq
    obtain ⟨r,hr,j,hj,he⟩ := hs q ((S.law _ _).mp hp)
    have hv := child_inside h hy (S.edge j)
    exact ⟨_,S.point r,(S.law _ _).mpr hr,_,S.point _,(S.law _ _).mpr hj,_,
      hv,S.edge j,S.complete h hx hv r he⟩
end Idempotent_Ultrafilters.Universe.Site
