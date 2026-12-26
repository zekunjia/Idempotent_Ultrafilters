module

public import Idempotent_Ultrafilters.CollapseIntermediate
public import Idempotent_Ultrafilters.CollapseLocal
public import Idempotent_Ultrafilters.CutSmall
public import Idempotent_Ultrafilters.UniverseProjectPair

/-!
# Small covers for sets of intermediate models

A maximal partial matching with the collapse height is constructed in
the intermediate model. Only the matched indices need be bounded in the
outer model; the original set need not itself be internally countable.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M N D : Set V} {A K : V} {G : Set (P K)}

private def Matching (R : V) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, (leftPart p = leftPart q ↔ rightPart p = rightPart q)

private theorem maximal_matching (h : TransitiveZF N) (hc : InternalChoice N)
    {X : V} (mx : X ∈ N) :
    ∃ R ∈ N, R ⊆ X ∧ Matching R ∧ ∀ p ∈ X, Matching (insert p R) → p ∈ R := by
  have defn : Definable N fun v : Env 1 => Matching (v 0) := by
    unfold Matching
    apply Tower.ball h (first N 0)
    apply Tower.ball h (first N 0).weaken
    have p := (first N 1).weaken
    have q := first N 2
    exact ((p.leftPart h).eq (q.leftPart h)).iff ((p.rightPart h).eq (q.rightPart h))
  obtain ⟨Q,mq,eq⟩ := h.power _ mx
  obtain ⟨B,mb,eb⟩ := defn.separate h mq
  have mem (r) : r ∈ B ↔ (r ∈ N ∧ r ⊆ X) ∧ Matching r := by rw [eb,eq]
  have ne : ∅ ∈ B := (mem _).mpr
    ⟨⟨h.empty,ZFSet.empty_subset _⟩,fun _ e => (ZFSet.notMem_empty _ e).elim⟩
  have chain (C) (mc : C ∈ N) (sc : C ⊆ B) (_ : ∃ x, x ∈ C) (ord : Tower.Chain C) :
      ZFSet.sUnion C ∈ B := by
    have good := fun r (hr : r ∈ C) => (mem r).mp (sc hr)
    refine (mem _).mpr ⟨⟨h.unions _ mc,?_⟩,?_⟩
    · intro p hp
      obtain ⟨r,hr,e⟩ := ZFSet.mem_sUnion.mp hp
      exact (good _ hr).1.2 e
    · intro p hp q hq
      obtain ⟨r,hr,pr⟩ := ZFSet.mem_sUnion.mp hp
      obtain ⟨s,hs,qs⟩ := ZFSet.mem_sUnion.mp hq
      rcases ord _ hr _ hs with sub|sub
      · exact (good s hs).2 _ (sub pr) _ qs
      · exact (good r hr).2 _ pr _ (sub qs)
  obtain ⟨R,hr,max⟩ := inclusion_max h (hc.picks h) mb ⟨_,ne⟩ chain
  obtain ⟨⟨mr,sr⟩,ok⟩ := (mem R).mp hr
  refine ⟨R,mr,sr,ok,fun p hp a => ?_⟩
  have sub : insert p R ⊆ X := by
    intro y hy
    rcases ZFSet.mem_insert_iff.mp hy with rfl|e
    · exact hp
    · exact sr e
  exact max _ ((mem _).mpr ⟨⟨insert_mem h (h.transitive mx hp) mr,sub⟩,a⟩)
    (fun _ e => ZFSet.mem_insert_of_mem _ e) (ZFSet.mem_insert _ _)

private theorem match_fresh {R : V} (ok : Matching R) {p : V}
    (fresh : ∀ q ∈ R, leftPart p ≠ leftPart q ∧ rightPart p ≠ rightPart q) :
    Matching (insert p R) := by
  intro a ha b hb
  rcases ZFSet.mem_insert_iff.mp ha with rfl|ma <;>
    rcases ZFSet.mem_insert_iff.mp hb with rfl|mb
  · simp
  · exact iff_of_false (fresh _ mb).1 (fresh _ mb).2
  · exact iff_of_false (fresh _ ma).1.symm (fresh _ ma).2.symm
  · exact ok a ma b mb

/-- Every set in the intermediate universe which is countable in the
full collapse has an internal covering map from a set in the core. -/
theorem mass_cover (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) (m : Intermediate e h G N)
    (cn : InternalChoice N) (ma : A ∈ N) (sm : SmallSet ((site h e.height).ext G) A) :
    ∃ C ∈ D, ∃ f : V → V, Endomap N f ∧ ∀ a ∈ A, ∃ x ∈ C, f x = a := by
  have hn := m.zf
  have mk := m.base e.height
  obtain ⟨X,mx,ex⟩ := cross_mem hn ma mk
  obtain ⟨R,mr,sr,ok,max⟩ := maximal_matching hn cn mx
  have eq {a b i j} (p : ZFSet.pair a i ∈ R) (q : ZFSet.pair b j ∈ R) :
      a = b ↔ i = j := by
    simpa only [leftPart_pair,rightPart_pair] using ok _ p _ q
  have fn : Functional R := fun _ _ _ p q => (eq p q).mp rfl
  let used := ZFSet.sep (fun i => ∃ a ∈ A, ZFSet.pair a i ∈ R) K
  have small : SmallSet ((site h e.height).ext G) used := by
    apply SmallSet.of_cover ((site h e.height).generic_extension h hg) sm
      (m.sub hg mr) fn
    exact fun _ hi => (ZFSet.mem_sep.mp hi).2
  obtain ⟨C,ck,sc⟩ := bounded e h hc hg (A := used)
    (fun _ hi => (ZFSet.mem_sep.mp hi).1) small
  have bound {a i} (ha : a ∈ A) (hi : i ∈ K) (p : ZFSet.pair a i ∈ R) : i ∈ C :=
    sc (ZFSet.mem_sep.mpr ⟨hi,a,ha,p⟩)
  have cover (a) (ha : a ∈ A) : ∃ i ∈ C, ZFSet.pair a i ∈ R := by
    by_contra no
    have fresh : Matching (insert (ZFSet.pair a C) R) := by
      apply match_fresh ok
      intro p hp
      obtain ⟨b,hb,i,hi,rfl⟩ := (ex p).mp (sr hp)
      have ic := bound hb hi hp
      rw [leftPart_pair,leftPart_pair,rightPart_pair,rightPart_pair]
      exact ⟨fun e => no ⟨i,ic,e.symm ▸ hp⟩,fun e => ZFSet.mem_irrefl C (e.symm ▸ ic)⟩
    have hit := max _ ((ex _).mpr ⟨a,ha,C,ck,rfl⟩) fresh
    exact ZFSet.mem_irrefl C (bound ha ck hit)
  have md := (e.ordinals _).mp ck
  obtain ⟨T,mt,et⟩ := relation_set hn (m.base (e.part md.1)) ma
    (R := fun i a => ZFSet.pair a i ∈ R)
    ((Term.param mr).relation (first N 0).weaken (first N 1) hn)
  have inv {i a} (p : ZFSet.pair i a ∈ T) : ZFSet.pair a i ∈ R := by
    obtain ⟨_,_,_,_,q,ep⟩ := (et _).mp p
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp ep
    exact q
  have ft : Functional T := fun _ _ _ p q => (eq (inv p) (inv q)).mpr rfl
  refine ⟨C,md.1,applyGraph T,fun t => (Term.param mt).app t hn (fun _ _ => ft),?_⟩
  intro a ha
  obtain ⟨i,hi,p⟩ := cover a ha
  exact ⟨i,hi,ft.apply_eq ((et _).mpr ⟨i,hi,a,ha,p,rfl⟩)⟩

end Idempotent_Ultrafilters.Universe.Collapse
