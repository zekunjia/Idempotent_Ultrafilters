module

public import Idempotent_Ultrafilters.RawName
public import Idempotent_Ultrafilters.UniverseTransitive

/-!
# Pairing and union for raw names over a coded forcing order

For pairing, label both inputs by every condition. To flatten two
successive edges, allow all common refinements of their labels. Both
names are ground sets; neither construction takes a filter as input.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

theorem pairing (h : TransitiveZF M) {G : Set P} (hg : IsFilter G) :
    ∀ x ∈ S.ext G, ∀ y ∈ S.ext G, ({x,y} : V) ∈ S.ext G := by
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := (S.mem_ext G _).mp hx
  obtain ⟨v,hv,rfl⟩ := (S.mem_ext G _).mp hy
  obtain ⟨t,ht,he⟩ := cross_mem h S.inside (h.pairing u hu v hv)
  refine (S.mem_ext G _).mpr ⟨t,ht,ZFSet.ext fun z => ?_⟩
  rw [S.mem_value,ZFSet.mem_pair]
  constructor
  · rintro ⟨p,_,w,hw,rfl⟩
    obtain ⟨_,_,_,ha,e⟩ := (he _).mp hw
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    rcases ZFSet.mem_pair.mp ha with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · obtain ⟨p,hp⟩ := hg.inhabited
    rintro (rfl|rfl)
    · exact ⟨p,hp,u,(he _).mpr ⟨_,S.point p,u,ZFSet.mem_pair.mpr (Or.inl rfl),rfl⟩,rfl⟩
    · exact ⟨p,hp,v,(he _).mpr ⟨_,S.point p,v,ZFSet.mem_pair.mpr (Or.inr rfl),rfl⟩,rfl⟩

private def flatEdge (x z : V) :=
  ∃ r ∈ S.carrier, ∃ t ∈ subs (ZFSet.sUnion (subs x)), z = ZFSet.pair r t ∧
    ∃ p ∈ S.carrier, ∃ q ∈ S.carrier, ∃ y ∈ subs x,
      S.refines r p ∧ S.refines r q ∧ ZFSet.pair p y ∈ x ∧ ZFSet.pair q t ∈ y

private theorem sub_mem (h : TransitiveZF M) {x : V} (hx : x ∈ M) : subs x ∈ M :=
  h.unions _ (h.unions _ hx)

private theorem flat_def (h : TransitiveZF M) {x : V} (hx : x ∈ M) :
    Definable M (fun v : Env 1 => S.flatEdge x (v 0)) := by
  unfold flatEdge
  apply Tower.bex h (Term.param S.inside)
  apply Tower.bex h (Term.param (sub_mem h (h.unions _ (sub_mem h hx))))
  let r := (first M 1).weaken
  let t := first M 2
  apply ((first M 0).weaken.weaken.eq (r.pair t h)).and
  apply Tower.bex h (Term.param S.inside)
  apply Tower.bex h (Term.param S.inside)
  apply Tower.bex h (Term.param (sub_mem h hx))
  let p := (first M 3).weaken.weaken
  let q := (first M 4).weaken
  let y := first M 5
  let a := r.weaken.weaken.weaken
  exact (S.test a p).and ((S.test a q).and (((Term.param hx).relation p y h).and
    (y.relation q t.weaken.weaken.weaken h)))

/-- The new edges can be bounded using just finitely many layers of x.
The intermediate target belongs to the second layer, and its outgoing
pairs lie in the third layer. -/
theorem union_graph (h : TransitiveZF M) {x : V} (hx : x ∈ M) :
    ∃ u ∈ M, ∀ r t, ZFSet.pair (S.code r) t ∈ u ↔
      ∃ p q y, r ≤ p ∧ r ≤ q ∧ ZFSet.pair (S.code p) y ∈ x ∧
        ZFSet.pair (S.code q) t ∈ y := by
  have hb := sub_mem h (h.unions _ (sub_mem h hx))
  obtain ⟨B,hB,hbound⟩ := Fusion.bound h S.inside hb
  obtain ⟨u,hu,he⟩ := (S.flat_def h hx).separate h hB
  refine ⟨u,hu,fun r t => ?_⟩
  rw [he]
  constructor
  · rintro ⟨_,a,_,b,_,e,c,hc,d,hd,y,_,hac,had,ey,et⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    obtain ⟨p,rfl⟩ := (S.elements _).mp hc
    obtain ⟨q,rfl⟩ := (S.elements _).mp hd
    exact ⟨p,q,y,(S.law r p).mp hac,(S.law r q).mp had,ey,et⟩
  · rintro ⟨p,q,y,hp,hq,ey,et⟩
    have hy : y ∈ subs x := child ey
    have ht : t ∈ subs (ZFSet.sUnion (subs x)) :=
      child (ZFSet.mem_sUnion.mpr ⟨y,hy,et⟩)
    exact ⟨hbound _ (S.point r) _ ht,_,S.point r,t,ht,rfl,_,S.point p,_,S.point q,y,hy,
      (S.law r p).mpr hp,(S.law r q).mpr hq,ey,et⟩

theorem unions (h : TransitiveZF M) {G : Set P} (hg : IsFilter G) :
    ∀ x ∈ S.ext G, ZFSet.sUnion x ∈ S.ext G := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := (S.mem_ext G _).mp hx
  obtain ⟨u,hu,he⟩ := S.union_graph h ha
  refine (S.mem_ext G _).mpr ⟨u,hu,ZFSet.ext fun z => ?_⟩
  rw [S.mem_value,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨r,hr,t,ht,rfl⟩
    obtain ⟨p,q,y,hp,hq,ey,et⟩ := (he r t).mp ht
    exact ⟨S.value G y,(S.mem_value G _ _).mpr ⟨p,hg.upward hr hp,y,ey,rfl⟩,
      (S.mem_value G _ _).mpr ⟨q,hg.upward hr hq,t,et,rfl⟩⟩
  · rintro ⟨b,hb,hz⟩
    obtain ⟨p,hp,y,ey,rfl⟩ := (S.mem_value G _ _).mp hb
    obtain ⟨q,hq,t,et,rfl⟩ := (S.mem_value G _ _).mp hz
    obtain ⟨r,hr,h₁,h₂⟩ := hg.common hp hq
    exact ⟨r,hr,t,(he r t).mpr ⟨p,q,y,h₁,h₂,ey,et⟩,rfl⟩

end Idempotent_Ultrafilters.Universe.Site
