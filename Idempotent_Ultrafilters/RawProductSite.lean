module

public import Idempotent_Ultrafilters.RawGeneric
public import Idempotent_Ultrafilters.RawMinimal
public import Idempotent_Ultrafilters.RawGather

/-!
# Ground-coded products and changes of ground

The product carrier uses ordered pairs of the original codes. A site can
also be reinterpreted over a larger transitive universe: its comparison
graph is a ground set, so no upward absoluteness assumption on a defining
formula for the order is needed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M N : Set V} {P Q : Type} [Preorder P] [Preorder Q]
  (S : Site M P) (T : Site M Q)

theorem order_graph (h : TransitiveZF M) :
    ∃ L ∈ M, ∀ p q, ZFSet.pair (S.code p) (S.code q) ∈ L ↔ p ≤ q := by
  obtain ⟨L,hl,he⟩ := relation_set h S.inside S.inside (R := S.refines)
    (S.test (first M 1) (first M 0).weaken)
  refine ⟨L,hl,fun p q => ?_⟩
  rw [he,← S.law]
  constructor
  · rintro ⟨a,_,b,_,t,eq⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact t
  · exact fun t => ⟨_,S.point p,_,S.point q,t,rfl⟩

noncomputable def rebase (h : TransitiveZF M) (hn : TransitiveZF N) (hs : M ⊆ N) :
    Site N P where
  carrier := S.carrier
  code := S.code
  inj := S.inj
  inside := hs S.inside
  elements := S.elements
  refines a b := ZFSet.pair a b ∈ (S.order_graph h).choose
  law := (S.order_graph h).choose_spec.2
  test := by
    intro k x y hx hy
    exact (Term.param (hs (S.order_graph h).choose_spec.1)).relation hx hy hn

def prodRefines (x y : V) :=
  ∃ a ∈ S.carrier, ∃ b ∈ T.carrier, ∃ c ∈ S.carrier, ∃ d ∈ T.carrier,
    x = ZFSet.pair a b ∧ y = ZFSet.pair c d ∧ S.refines a c ∧ T.refines b d

noncomputable def prod (h : TransitiveZF M) : Site M (P × Q) where
  carrier := (cross_mem h S.inside T.inside).choose
  code p := ZFSet.pair (S.code p.1) (T.code p.2)
  inj := by
    intro p q e
    obtain ⟨a,b⟩ := ZFSet.pair_inj.mp e
    exact Prod.ext (S.inj a) (T.inj b)
  inside := (cross_mem h S.inside T.inside).choose_spec.1
  elements := by
    intro z
    rw [(cross_mem h S.inside T.inside).choose_spec.2]
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      obtain ⟨p,rfl⟩ := (S.elements _).mp ha
      obtain ⟨q,rfl⟩ := (T.elements _).mp hb
      exact ⟨(p,q),rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨_,S.point p.1,_,T.point p.2,rfl⟩
  refines := S.prodRefines T
  law := by
    intro p q
    constructor
    · rintro ⟨a,_,b,_,c,_,d,_,e,f,hs,ht⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp f
      exact ⟨(S.law _ _).mp hs,(T.law _ _).mp ht⟩
    · exact fun e => ⟨_,S.point p.1,_,T.point p.2,_,S.point q.1,_,T.point q.2,rfl,rfl,
        (S.law _ _).mpr e.1,(T.law _ _).mpr e.2⟩
  test := by
    intro k x y hx hy
    unfold prodRefines
    apply Tower.bex h (Term.param S.inside)
    apply Tower.bex h (Term.param T.inside)
    apply Tower.bex h (Term.param S.inside)
    apply Tower.bex h (Term.param T.inside)
    have a := (first M k).weaken.weaken.weaken
    have b := (first M (k+1)).weaken.weaken
    have c := (first M (k+2)).weaken
    have d := first M (k+3)
    exact (hx.weaken.weaken.weaken.weaken.eq (a.pair b h)).and
      ((hy.weaken.weaken.weaken.weaken.eq (c.pair d h)).and ((S.test a c).and (T.test b d)))

variable {G : Set (P × Q)}

theorem prod_hit (h : TransitiveZF M) (hg : (S.prod T h).GroundGeneric G)
    {R : V → V → Prop} (hr : Definable M (fun v : Env 2 => R (v 0) (v 1)))
    (hd : Dense {p : P × Q | R (S.code p.1) (T.code p.2)}) :
    ∃ p ∈ G, R (S.code p.1) (T.code p.2) := by
  obtain ⟨B,hb,he⟩ := relation_set h S.inside T.inside (R := R) hr
  have law (p : P × Q) : (S.prod T h).code p ∈ B ↔ R (S.code p.1) (T.code p.2) := by
    change ZFSet.pair _ _ ∈ B ↔ _
    rw [he]
    constructor
    · rintro ⟨a,_,b,_,d,eq⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
      exact d
    · exact fun d => ⟨_,S.point p.1,_,T.point p.2,d,rfl⟩
  have dense : Dense {p | (S.prod T h).code p ∈ B} := by
    intro p
    obtain ⟨q,hq,e⟩ := hd p
    exact ⟨q,(law q).mpr hq,e⟩
  obtain ⟨p,hp,hp'⟩ := hg.2 B hb dense
  exact ⟨p,hp,(law p).mp hp'⟩

theorem fst_filter (hg : IsFilter G) : IsFilter (Prod.fst '' G) := by
  refine ⟨hg.inhabited.image _,?_,?_⟩
  · rintro _ q ⟨p,hp,rfl⟩ e
    exact ⟨(q,p.2),hg.upward hp ⟨e,le_rfl⟩,rfl⟩
  · rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    obtain ⟨r,hr,rp,rq⟩ := hg.common hp hq
    exact ⟨_,Set.mem_image_of_mem Prod.fst hr,rp.1,rq.1⟩

theorem snd_filter (hg : IsFilter G) : IsFilter (Prod.snd '' G) := by
  refine ⟨hg.inhabited.image _,?_,?_⟩
  · rintro _ q ⟨p,hp,rfl⟩ e
    exact ⟨(p.1,q),hg.upward hp ⟨le_rfl,e⟩,rfl⟩
  · rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    obtain ⟨r,hr,rp,rq⟩ := hg.common hp hq
    exact ⟨_,Set.mem_image_of_mem Prod.snd hr,rp.2,rq.2⟩

theorem prod_fst_generic (h : TransitiveZF M) (hg : (S.prod T h).GroundGeneric G) :
    S.GroundGeneric (Prod.fst '' G) := by
  refine ⟨fst_filter hg.1,fun B hb hd => ?_⟩
  have den : Dense {p : P × Q | S.code p.1 ∈ B} := by
    intro p
    obtain ⟨q,hq,e⟩ := hd p.1
    exact ⟨(q,p.2),hq,e,le_rfl⟩
  obtain ⟨p,hp,e⟩ := S.prod_hit T h hg (R := fun x _ => x ∈ B)
    ((first M 1).mem (Term.param hb)) den
  exact ⟨_,Set.mem_image_of_mem Prod.fst hp,e⟩

end Idempotent_Ultrafilters.Universe.Site
