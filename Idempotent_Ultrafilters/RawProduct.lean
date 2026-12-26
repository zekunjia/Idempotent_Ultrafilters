module

public import Idempotent_Ultrafilters.RawProductSite

/-!
# Product genericity over the intermediate model

For every name for a dense requirement, a dense set of product conditions
either witnesses a hit or rules out every stronger hit. The latter case
contradicts density in the actual first-coordinate extension by atomic
truth and directedness. In particular the name need not be forced dense
by all conditions, and the ground need not be externally countable.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P Q : Type} [Preorder P] [Preorder Q]
  (S : Site M P) (T : Site M Q)
  {G : Set (P × Q)} {F : Set P} {x : V}

def ProductDecision (x p q : V) :=
  S.memberAt p (S.standard q) x ∨
    ¬ ∃ c ∈ S.carrier, ∃ d ∈ T.carrier,
      S.refines c p ∧ T.refines d q ∧ S.memberAt c (S.standard d) x

theorem product_decision_def (h : TransitiveZF M) (hx : x ∈ M) :
    Definable M (fun v : Env 2 => S.ProductDecision T x (v 0) (v 1)) := by
  unfold ProductDecision
  let p := first M 1
  let q := (first M 0).weaken
  apply (S.memberAt_def h p (S.standard_term h q) (Term.param hx)).or
  apply Definable.neg
  apply Tower.bex h (Term.param S.inside)
  apply Tower.bex h (Term.param T.inside)
  let c := (first M 2).weaken
  let d := first M 3
  exact (S.test c p.weaken.weaken).and ((T.test d q.weaken.weaken).and
    (S.memberAt_def h c (S.standard_term h d) (Term.param hx)))

theorem product_decision_dense (x : V) :
    Dense {p : P × Q | S.ProductDecision T x (S.code p.1) (T.code p.2)} := by
  intro p
  by_cases e : ∃ c ∈ S.carrier, ∃ d ∈ T.carrier,
      S.refines c (S.code p.1) ∧ T.refines d (T.code p.2) ∧ S.memberAt c (S.standard d) x
  · obtain ⟨c,hc,d,hd,ep,eq,he⟩ := e
    obtain ⟨u,rfl⟩ := (S.elements _).mp hc
    obtain ⟨v,rfl⟩ := (T.elements _).mp hd
    exact ⟨(u,v),Or.inl he,(S.law _ _).mp ep,(T.law _ _).mp eq⟩
  · exact ⟨p,Or.inr e,le_rfl⟩

theorem product_atomic (h : TransitiveZF M) (hf : S.GroundGeneric F)
    (hx : x ∈ M) (q : Q) :
    T.code q ∈ S.value F x ↔ ∃ p ∈ F, S.memberAt (S.code p) (S.standard (T.code q)) x := by
  have hm := S.standard_mem h (T.internal h q)
  have he := S.atomic_mem_truth hf.1 (S.meets h hf) hm hx
  rw [S.standard_value hf.1.inhabited] at he
  exact he.trans (exists_congr fun p => and_congr_right fun _ => (S.member_iff h hm hx p).symm)

theorem prod_snd_hit (h : TransitiveZF M) (hg : (S.prod T h).GroundGeneric G)
    {B : V} (hb : B ∈ S.ext (Prod.fst '' G)) (hd : Dense {q | T.code q ∈ B}) :
    ∃ q ∈ Prod.snd '' G, T.code q ∈ B := by
  obtain ⟨x,hx,rfl⟩ := (S.mem_ext _ _).mp hb
  have hf := S.prod_fst_generic T h hg
  obtain ⟨p,hp,hpos|hneg⟩ := S.prod_hit T h hg (R := S.ProductDecision T x)
    (S.product_decision_def T h hx) (S.product_decision_dense T x)
  · exact ⟨_,Set.mem_image_of_mem Prod.snd hp,(S.product_atomic T h hf hx _).mpr
      ⟨_,Set.mem_image_of_mem Prod.fst hp,hpos⟩⟩
  · obtain ⟨q,hq,hqp⟩ := hd p.2
    obtain ⟨u,hu,he⟩ := (S.product_atomic T h hf hx q).mp hq
    obtain ⟨r,_,erp,eru⟩ := hf.1.common (Set.mem_image_of_mem Prod.fst hp) hu
    have hm := S.standard_mem h (T.internal h q)
    have hr := (S.member_iff h hm hx r).mpr
      (Assertion.stronger _ eru ((S.member_iff h hm hx u).mp he))
    exact (hneg ⟨_,S.point r,_,T.point q,(S.law _ _).mpr erp,(T.law _ _).mpr hqp,hr⟩).elim

theorem prod_snd_generic (h : TransitiveZF M) (hg : (S.prod T h).GroundGeneric G)
    (T' : Site (S.ext (Prod.fst '' G)) Q) (he : ∀ q, T'.code q = T.code q) :
    T'.GroundGeneric (Prod.snd '' G) := by
  refine ⟨snd_filter hg.1,fun B hb hd => ?_⟩
  simp only [he] at hd ⊢
  exact S.prod_snd_hit T h hg hb hd

theorem prod_snd_ground (h : TransitiveZF M) (hg : (S.prod T h).GroundGeneric G) :
    T.GroundGeneric (Prod.snd '' G) :=
  ⟨snd_filter hg.1,fun _ hb => S.prod_snd_hit T h hg (S.includes h (fst_filter hg.1) hb)⟩

/-- Canonical second site over the first generic extension. -/
noncomputable def prodTail (h : TransitiveZF M) (hg : (S.prod T h).GroundGeneric G) :
    Site (S.ext (Prod.fst '' G)) Q :=
  T.rebase h (S.generic_extension h (S.prod_fst_generic T h hg)) (S.includes h (fst_filter hg.1))

theorem prod_tail_generic (h : TransitiveZF M) (hg : (S.prod T h).GroundGeneric G) :
    (S.prodTail T h hg).GroundGeneric (Prod.snd '' G) :=
  S.prod_snd_generic T h hg _ (fun _ => rfl)

end Idempotent_Ultrafilters.Universe.Site
