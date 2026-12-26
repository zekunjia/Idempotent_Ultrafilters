module

public import Idempotent_Ultrafilters.RawGeneric
public import Idempotent_Ultrafilters.UniverseChoicePicks

/-!
# Internal maximal antichains in a forcing order

The carrier of the order and the refinement test are internal. Applying
the internal maximality principle to antichains in a coded dense set
produces a maximal antichain that is itself coded in the ground.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName Set

variable {M : Set V} {I : Type} [Preorder I] (S : Site M I)

def Together (p q : I) : Prop := ∃ r, r ≤ p ∧ r ≤ q

structure MaximalFamily (A : Set I) : Prop where
  coded : S.Coded (fun p => p ∈ A)
  apart : A.Pairwise fun p q => ¬ Together p q
  cover : ∀ p, ∃ q ∈ A, Together p q

def Overlap (x y : V) : Prop :=
  ∃ z ∈ S.carrier, S.refines z x ∧ S.refines z y

theorem overlap_def (h : TransitiveZF M) {k : ℕ} {x y : Env k → V}
    (hx : Term M x) (hy : Term M y) : Definable M fun v => S.Overlap (x v) (y v) := by
  unfold Overlap
  apply Tower.bex h (Term.param S.inside)
  exact (S.test (first M k) hx.weaken).and (S.test (first M k) hy.weaken)

theorem overlap_iff (p q : I) : S.Overlap (S.code p) (S.code q) ↔ Together p q := by
  constructor
  · rintro ⟨z,hz,ex,ey⟩
    obtain ⟨r,rfl⟩ := (S.elements _).mp hz
    exact ⟨r,(S.law _ _).mp ex,(S.law _ _).mp ey⟩
  · rintro ⟨r,ex,ey⟩
    exact ⟨_,S.point r,(S.law _ _).mpr ex,(S.law _ _).mpr ey⟩

private def IndependentCodes (A : V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, S.Overlap x y → x = y

private theorem independent_def (h : TransitiveZF M) :
    Definable M fun v : Env 1 => S.IndependentCodes (v 0) := by
  unfold IndependentCodes
  apply Tower.ball h (first M 0)
  apply Tower.ball h (first M 0).weaken
  have x := (first M 1).weaken
  have y := first M 2
  exact (S.overlap_def h x y).imp (x.eq y)

private theorem independent_insert {A x : V} (ha : S.IndependentCodes A)
    (hn : ∀ y ∈ A, ¬ S.Overlap x y) : S.IndependentCodes (insert x A) := by
  intro a ha' b hb e
  rcases ZFSet.mem_insert_iff.mp ha' with rfl|hma
  · rcases ZFSet.mem_insert_iff.mp hb with rfl|hmb
    · rfl
    · exact (hn _ hmb e).elim
  · rcases ZFSet.mem_insert_iff.mp hb with rfl|hmb
    · obtain ⟨z,hz,za,zb⟩ := e
      exact (hn _ hma ⟨z,hz,zb,za⟩).elim
    · exact ha a hma b hmb e

theorem maximal_inside (h : TransitiveZF M) (hc : InternalChoice M)
    {D : Set I} (hd : S.Coded (fun p => p ∈ D)) (dense : Dense D) :
    ∃ A ⊆ D, S.MaximalFamily A := by
  obtain ⟨t,ht,et⟩ := hd
  obtain ⟨P,hp,ep⟩ := h.power _ S.inside
  obtain ⟨B,hb,eb⟩ := ((Tower.sub h (first M 0) (Term.param ht)).and
    (S.independent_def h)).separate h hp
  have mem (A : V) : A ∈ B ↔ (A ∈ M ∧ A ⊆ S.carrier) ∧ A ⊆ t ∧ S.IndependentCodes A := by
    rw [eb,ep]
  have ne : ∃ A, A ∈ B := by
    refine ⟨∅,(mem _).mpr ⟨⟨h.empty,?_⟩,?_,?_⟩⟩
    · exact fun _ hx => (ZFSet.notMem_empty _ hx).elim
    · exact fun _ hx => (ZFSet.notMem_empty _ hx).elim
    · exact fun _ hx => (ZFSet.notMem_empty _ hx).elim
  have chain (C : V) (hC : C ∈ M) (sub : C ⊆ B) (_ : ∃ x, x ∈ C)
      (ord : ∀ x ∈ C, ∀ y ∈ C, x ⊆ y ∨ y ⊆ x) : ZFSet.sUnion C ∈ B := by
    have good := fun a (ha : a ∈ C) => (mem a).mp (sub ha)
    refine (mem _).mpr ⟨⟨h.unions _ hC,?_⟩,?_,?_⟩
    · intro x hx
      obtain ⟨a,ha,hx'⟩ := ZFSet.mem_sUnion.mp hx
      exact (good a ha).1.2 hx'
    · intro x hx
      obtain ⟨a,ha,hx'⟩ := ZFSet.mem_sUnion.mp hx
      exact (good a ha).2.1 hx'
    · intro x hx y hy e
      obtain ⟨a,ha,hx'⟩ := ZFSet.mem_sUnion.mp hx
      obtain ⟨b,hb',hy'⟩ := ZFSet.mem_sUnion.mp hy
      rcases ord _ ha _ hb' with le|le
      · exact (good b hb').2.2 _ (le hx') _ hy' e
      · exact (good a ha).2.2 _ hx' _ (le hy') e
  obtain ⟨A,ha,mx⟩ := inclusion_max h (hc.picks h) hb ne chain
  obtain ⟨⟨wa,sa⟩,st,ind⟩ := (mem _).mp ha
  refine ⟨{p | S.code p ∈ A},fun p hp' => (et p).mpr (st hp'),
    ⟨A,wa,fun _ => Iff.rfl⟩,?_,?_⟩
  · intro p hp' q hq ne' e
    exact ne' (S.inj (ind _ hp' _ hq ((S.overlap_iff p q).mpr e)))
  · intro p
    obtain ⟨q,hq,le⟩ := dense p
    by_contra hn
    have dis (x : V) (hx : x ∈ A) : ¬ S.Overlap (S.code q) x := by
      obtain ⟨r,rfl⟩ := (S.elements _).mp (sa hx)
      intro e
      obtain ⟨u,uq,ur⟩ := (S.overlap_iff q r).mp e
      exact hn ⟨r,hx,u,uq.trans le,ur⟩
    have big : insert (S.code q) A ∈ B := by
      refine (mem _).mpr ⟨⟨insert_mem h (S.internal h q) wa,?_⟩,?_,S.independent_insert ind dis⟩
      · intro x hx
        rcases ZFSet.mem_insert_iff.mp hx with rfl|hx
        · exact S.point q
        · exact sa hx
      · intro x hx
        rcases ZFSet.mem_insert_iff.mp hx with rfl|hx
        · exact (et q).mp hq
        · exact st hx
    have hit := mx _ big (fun _ e => ZFSet.mem_insert_of_mem _ e) (ZFSet.mem_insert _ _)
    exact hn ⟨q,hit,q,le,le_rfl⟩

/-- Pairwise compatibility and hits on the ground dense sets already
force directedness. No greatest lower bounds need exist. -/
theorem generic_of_hits (h : TransitiveZF M) {G : Set I}
    (up : ∀ p q : I, p ∈ G → p ≤ q → q ∈ G)
    (ok : ∀ p q : I, p ∈ G → q ∈ G → Together p q)
    (hit : ∀ t ∈ M, Dense {p | S.code p ∈ t} → ∃ p ∈ G, S.code p ∈ t) :
    S.GroundGeneric G := by
  obtain ⟨p,hp,_⟩ := hit _ S.inside (fun p => ⟨p,S.point p,le_rfl⟩)
  refine ⟨⟨⟨p,hp⟩,fun {a b} => up a b,?_⟩,hit⟩
  intro a b ha hb
  let D := {r : I | (r ≤ a ∧ r ≤ b) ∨ ¬ Together r a ∨ ¬ Together r b}
  have den : Dense D := by
    intro q
    by_cases e : Together q a
    · obtain ⟨r,rq,ra⟩ := e
      by_cases f : Together r b
      · obtain ⟨u,ur,ub⟩ := f
        exact ⟨u,.inl ⟨ur.trans ra,ub⟩,ur.trans rq⟩
      · exact ⟨r,.inr (.inr f),rq⟩
    · exact ⟨q,.inr (.inl e),le_rfl⟩
  have code : S.Coded (fun r => r ∈ D) := by
    apply S.coded_of_def h (R := fun r =>
      (S.refines r (S.code a) ∧ S.refines r (S.code b)) ∨
        ¬ S.Overlap r (S.code a) ∨ ¬ S.Overlap r (S.code b))
    · have x := first M 0
      have y := Term.param (n := 1) (S.internal h a)
      have z := Term.param (n := 1) (S.internal h b)
      exact ((S.test x y).and (S.test x z)).or
        ((S.overlap_def h x y).neg.or (S.overlap_def h x z).neg)
    · intro r
      rw [S.law,S.law,S.overlap_iff,S.overlap_iff]
      rfl
  obtain ⟨t,ht,et⟩ := code
  obtain ⟨r,hr,he⟩ := hit t ht fun q => by
    obtain ⟨r,er,rq⟩ := den q
    exact ⟨r,(et r).mp er,rq⟩
  refine ⟨r,hr,?_⟩
  rcases (et r).mpr he with e|e|e
  · exact e
  · exact (e (ok r a hr ha)).elim
  · exact (e (ok r b hr hb)).elim

end Idempotent_Ultrafilters.Universe.Site
