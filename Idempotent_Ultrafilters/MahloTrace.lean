module

public import Idempotent_Ultrafilters.CollapseBits
public import Idempotent_Ultrafilters.CutBooks
public import Idempotent_Ultrafilters.UniverseProjectPair

/-! # Reflecting a trace of a new subset to an earlier collapse -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

noncomputable section


variable {M D D' : Set V} {K a d x : V} {G : Set (P K)}

namespace Reflection

def decides (S : Site M (P K)) (x y p : V) :=
  S.memberAt p (S.standard y) x ∨
    ∀ q ∈ S.carrier, S.refines q p → ¬ S.memberAt q (S.standard y) x

theorem decides_def (S : Site M (P K)) (h : TransitiveZF M) (hx : x ∈ M)
    {k : ℕ} {y p : Env k → V} (hy : Term M y) (hp : Term M p) :
    Definable M fun v => decides S x (y v) (p v) := by
  have s := S.standard_term h hy
  apply (S.memberAt_def h hp s (Term.param hx)).or
  apply Tower.ball h (Term.param S.inside)
  let q := first M k
  exact (S.test q hp.weaken).imp (S.memberAt_def h q s.weaken (Term.param hx)).neg

theorem value_iff (S : Site M (P K)) (h : TransitiveZF M) (hg : S.GroundGeneric G)
    (hx : x ∈ M) {y : V} (hy : y ∈ M) {p : P K} (hp : p ∈ G)
    (hd : decides S x y (S.code p)) :
    y ∈ S.value G x ↔ S.memberAt (S.code p) (S.standard y) x := by
  have my := S.standard_mem h hy
  have he := S.atomic_mem_truth hg.1 (S.meets h hg) my hx
  rw [S.standard_value hg.1.inhabited] at he
  rw [he]
  constructor
  · rintro ⟨q,hq,hf⟩
    obtain ⟨r,_,rp,rq⟩ := hg.1.common hp hq
    exact hd.resolve_right fun neg => neg _ (S.point r) ((S.law _ _).mpr rp)
      ((S.member_iff h my hx r).mpr ((Name.membership _ _).stronger rq hf))
  · exact fun e => ⟨p,hp,(S.member_iff h my hx p).mp e⟩

/-- The ground requests address one bit by a condition and an arbitrary
element of the inaccessible cut. -/
theorem requests (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hd : d ∈ M) (hx : x ∈ M) :
    let S := site h e.height
    ∃ R ∈ M, ∀ p ∈ S.carrier, ∀ y ∈ d, ∀ q,
      ZFSet.pair (ZFSet.pair p y) q ∈ R ↔
        q ∈ S.carrier ∧ S.refines q p ∧ decides S x y q := by
  intro S
  obtain ⟨A,ma,bound⟩ := Fusion.bound h S.inside hd
  let T := fun z q => S.refines q (leftPart z) ∧ decides S x (rightPart z) q
  have dt : Definable M fun v : Env 2 => T (v 0) (v 1) :=
    (S.test (first M 0).weaken ((first M 1).leftPart h)).and
      (decides_def S h hx ((first M 1).rightPart h) (first M 0).weaken)
  obtain ⟨R,mr,er⟩ := relation_set h ma S.inside dt
  refine ⟨R,mr,fun p mp y my q => ?_⟩
  rw [er]
  constructor
  · rintro ⟨z,_,w,mw,t,eq⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact ⟨mw,by simpa only [T,leftPart_pair,rightPart_pair] using t⟩
  · rintro ⟨mq,r⟩
    exact ⟨_,bound _ mp _ my,_,mq,by simpa only [T,leftPart_pair,rightPart_pair],rfl⟩

theorem rows_core (e : InaccessibleCut M D K) (small : InaccessibleCut M D' a)
    {p : Condition K} (m : p.val ∈ D') : ∀ z ∈ p.val, Row a z := by
  intro z hz
  obtain ⟨X,k,i,n,y,hy,rfl⟩ := p.row z hz
  have d := small.core
  have pair := (descend_pair d m hz).1
  have x := (descend_pair d (d.pairing _ pair _ pair)
    (ZFSet.mem_pair.mpr (Or.inl rfl))).1
  exact ⟨X,(small.ordinals X).mpr ⟨x,e.ordinal.mem k⟩,i,n,y,hy,rfl⟩

def Captures (D D' : Set V) (R : V) : Prop :=
  ∀ u ∈ D', (∃ v ∈ D, ZFSet.pair u v ∈ R) → ∃ v ∈ D', ZFSet.pair u v ∈ R

variable {R : V}

theorem hit (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hg : (site h e.height).GroundGeneric G) (hx : x ∈ M)
    (small : InaccessibleCut M D' a) (ha : a ∈ K) (inc : D' ⊆ D)
    (ed : ∀ y, y ∈ d ↔ y ∈ D)
    (er : ∀ p ∈ (site h e.height).carrier, ∀ y ∈ d, ∀ q,
      ZFSet.pair (ZFSet.pair p y) q ∈ R ↔
        q ∈ (site h e.height).carrier ∧ (site h e.height).refines q p ∧
          decides (site h e.height) x y q)
    (cap : Captures D D' R) {y : V} (my : y ∈ D') :
    ∃ p ∈ G, (decode K p).val ∈ (site h small.height).carrier ∧
      decides (site h e.height) x y (decode K p).val := by
  let S := site h e.height
  let T := site h small.height
  have sub := e.ordinal.subset_of_mem ha
  have test := decides_def S h hx (Term.param (small.part my)) (first M 0)
  obtain ⟨A,mA,ea⟩ := test.separate h T.inside
  have den (p : Condition a) : ∃ q : Condition a, q ≤ p ∧ q.val ∈ A := by
    let r := Condition.includeRows sub p
    have pt (u : Condition K) : u.val ∈ S.carrier :=
      ((carrier h e.height).choose_spec.2 _).mpr ⟨u,rfl⟩
    have exists_dec : ∃ q : Condition K, q ≤ r ∧ decides S x y q.val := by
      by_cases pos : ∃ q : Condition K, q ≤ r ∧ S.memberAt q.val (S.standard y) x
      · obtain ⟨q,l,b⟩ := pos
        exact ⟨q,l,.inl b⟩
      refine ⟨r,le_rfl,.inr ?_⟩
      intro z mz le m
      obtain ⟨q,rfl⟩ := (S.elements _).mp mz
      exact pos ⟨decode K q,le,m⟩
    obtain ⟨q,hq,dec⟩ := exists_dec
    have rule := er _ (pt r) y ((ed _).mpr (inc my))
    obtain ⟨v,mv,vR⟩ := cap _ (ordered_mem small.core (core_condition small p) my)
      ⟨_,core_condition e q,(rule _).mpr ⟨pt q,hq,dec⟩⟩
    obtain ⟨cv,le,dv⟩ := (rule _).mp vR
    obtain ⟨s,rfl⟩ := (S.elements _).mp cv
    let t : Condition a := ⟨_,(decode K s).fin,(decode K s).graph,
      rows_core e small (p := decode K s) mv⟩
    exact ⟨t,le,(ea _).mpr ⟨((carrier h small.height).choose_spec.2 _).mpr ⟨t,rfl⟩,dv⟩⟩
  obtain ⟨r,⟨p,hp,eq⟩,he⟩ := restricted_dense h e.height small.height sub hg mA den
  refine ⟨p,hp,?_⟩
  rw [← eq]
  exact (ea _).mp he

end Reflection

end

end Idempotent_Ultrafilters.Universe.Collapse
