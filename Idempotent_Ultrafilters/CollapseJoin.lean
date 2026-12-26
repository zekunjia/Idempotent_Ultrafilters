module

public import Idempotent_Ultrafilters.CollapseFactor

/-!
# Reassembling a collapse from successive generics

For a ground dense subset of a product, the section along the first
generic is dense in the second order: for each possible second coordinate,
the conditions allowing a hit below it already form a ground dense set.
The second generic meets that section in the first extension.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Site

variable {P Q : Type} [Preorder P] [Preorder Q]
    (S : Site M P) (T : Site M Q) {G : Set P} {H : Set Q}

theorem prod_filter (hg : IsFilter G) (hh : IsFilter H) : IsFilter (G ×ˢ H) := by
  refine ⟨hg.inhabited.prod hh.inhabited,?_,?_⟩
  · intro p q hp hle
    exact ⟨hg.upward hp.1 hle.1,hh.upward hp.2 hle.2⟩
  · intro p q hp hq
    obtain ⟨a,ha,hap,haq⟩ := hg.common hp.1 hq.1
    obtain ⟨b,hb,hbp,hbq⟩ := hh.common hp.2 hq.2
    exact ⟨(a,b),⟨ha,hb⟩,⟨hap,hbp⟩,⟨haq,hbq⟩⟩

theorem prod_refine_snd (h : TransitiveZF M) (hg : S.GroundGeneric G)
    {D : V} (hd : D ∈ M) (den : Dense {p | (S.prod T h).code p ∈ D}) (q : Q) :
    ∃ r ≤ q, ∃ p ∈ G, ZFSet.pair (S.code p) (T.code r) ∈ D := by
  have test : Definable M fun v : Env 1 =>
      ∃ b ∈ T.carrier, T.refines b (T.code q) ∧ ZFSet.pair (v 0) b ∈ D := by
    apply Tower.bex h (Term.param T.inside)
    exact (T.test (first M 1) (Term.param (T.internal h q))).and
      ((Term.param hd).relation (first M 0).weaken (first M 1) h)
  obtain ⟨A,hA,eA⟩ := test.separate h S.inside
  have hd' : Dense {p | S.code p ∈ A} := by
    intro p
    obtain ⟨r,hr,hle⟩ := den (p,q)
    exact ⟨r.1,(eA _).mpr ⟨S.point _,_,T.point r.2,(T.law _ _).mpr hle.2,hr⟩,hle.1⟩
  obtain ⟨p,hp,hpa⟩ := hg.2 A hA hd'
  obtain ⟨_,b,hb,hr,e⟩ := (eA _).mp hpa
  obtain ⟨r,rfl⟩ := (T.elements _).mp hb
  exact ⟨r,(T.law _ _).mp hr,p,hp,e⟩

theorem reverse_product (h : TransitiveZF M) (hg : S.GroundGeneric G)
    (T' : Site (S.ext G) Q) (he : ∀ q, T'.code q = T.code q) (hh : T'.GroundGeneric H) :
    (S.prod T h).GroundGeneric (G ×ˢ H) := by
  refine ⟨prod_filter hg.1 hh.1,?_⟩
  intro D hd den
  have hn := S.generic_extension h hg
  have sub := S.includes h hg.1
  have test : Definable (S.ext G) fun v : Env 1 =>
      ∃ a ∈ S.labels G, ZFSet.pair a (v 0) ∈ D := by
    apply Tower.bex hn (Term.param (S.generic_mem h hg.1))
    exact (Term.param (sub hd)).relation (first _ 1) (first _ 0).weaken hn
  obtain ⟨B,hB,eB⟩ := test.separate hn (sub T.inside)
  have hd' : Dense {q | T'.code q ∈ B} := by
    intro q
    obtain ⟨r,hr,p,hp,e⟩ := S.prod_refine_snd T h hg hd den q
    exact ⟨r,(eB _).mpr (by rw [he]; exact ⟨T.point r,_,S.code_mem_labels hp,e⟩),hr⟩
  obtain ⟨q,hq,hqb⟩ := hh.2 B hB hd'
  rw [he] at hqb
  obtain ⟨_,a,ha,e⟩ := (eB _).mp hqb
  obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp ha
  exact ⟨(p.val,q),⟨p.property,hq⟩,e⟩

theorem reverse_product_ext (h : TransitiveZF M) (hg : S.GroundGeneric G)
    (T' : Site (S.ext G) Q) (he : ∀ q, T'.code q = T.code q) (hh : T'.GroundGeneric H) :
    (S.prod T h).ext (G ×ˢ H) = T'.ext H := by
  have pe := S.prod_ext T h (S.reverse_product T h hg T' he hh)
  have ef : Prod.fst '' (G ×ˢ H) = G := by
    obtain ⟨q,hq⟩ := hh.1.inhabited
    exact Set.ext fun p => ⟨by rintro ⟨_,hp,rfl⟩; exact hp.1,fun hp => ⟨(p,q),⟨hp,hq⟩,rfl⟩⟩
  have es : Prod.snd '' (G ×ˢ H) = H := by
    obtain ⟨p,hp⟩ := hg.1.inhabited
    exact Set.ext fun q => ⟨by rintro ⟨_,hq,rfl⟩; exact hq.2,fun hq => ⟨(p,q),⟨hp,hq⟩,rfl⟩⟩
  rw [ef,es] at pe
  exact pe T' he

end Site

namespace Collapse

theorem join_generic (h : TransitiveZF M) {K a b : V} (hk : K ∈ M) (ha : a ∈ M) (hb : b ∈ M)
    (eu : K = a ∪ b) (hd : ∀ X ∈ a, X ∉ b) {G : Set (P a)} (hg : (site h ha).GroundGeneric G)
    (hn : TransitiveZF ((site h ha).ext G)) (hb' : b ∈ (site h ha).ext G)
    {H : Set (P b)} (hh : (site hn hb').GroundGeneric H) :
    ∃ J, (site h hk).GroundGeneric J ∧ (site h hk).ext J = (site hn hb').ext H := by
  obtain ⟨e,he,_⟩ := split h hk ha hb eu hd
  let W := (site h ha).prod (site h hb) h
  have hi : W.GroundIso (site h hk) e.symm := (site h hk).map_inverse W e he
  have hp := (site h ha).reverse_product (site h hb) h hg (site hn hb') (fun _ => rfl) hh
  have pe := (site h ha).reverse_product_ext (site h hb) h hg (site hn hb') (fun _ => rfl) hh
  exact ⟨_,W.map_generic (site h hk) h e.symm hi hp,
    (W.map_ext (site h hk) h e.symm hi hp).trans pe⟩

theorem join_over (h : TransitiveZF M) {K a b : V} (hk : K ∈ M) (ha : a ∈ M) (hb : b ∈ M)
    (eu : K = a ∪ b) (hd : ∀ X ∈ a, X ∉ b) {G : Set (P a)} (hg : (site h ha).GroundGeneric G)
    (hn : TransitiveZF N) (eq : (site h ha).ext G = N) (hb' : b ∈ N)
    {H : Set (P b)} (hh : (site hn hb').GroundGeneric H) :
    ∃ J, (site h hk).GroundGeneric J ∧ (site h hk).ext J = (site hn hb').ext H := by
  subst N
  exact join_generic h hk ha hb eu hd hg hn hb' hh

end Collapse

end Idempotent_Ultrafilters.Universe
