module

public import Idempotent_Ultrafilters.UniverseDC
public import Idempotent_Ultrafilters.RawGather
public import Idempotent_Ultrafilters.RawPath

/-!
# Descending dependent choice through common reals

A well-ordered real cover gives a partial deterministic transition table
with real labels. Choose a path of *edges* in the larger model. Its labels
form a sequence of reals, hence belong as a single coded sequence to the
smaller model. The initial state and that table then replay the path there.
No choice of a label for every state is required.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace DCRoute

variable {A R g : V}

/-- Well-formed labelled steps which are both in the table and in the
original relation. -/
theorem nodes (h : TransitiveZF M) (ha : A ∈ M) (hr : R ∈ M) (hg : g ∈ M) :
    ∃ B ∈ M, ∀ z, z ∈ B ↔ ∃ x ∈ A, ∃ t ∈ reals M, ∃ y ∈ A,
      ZFSet.pair (ZFSet.pair x (real t)) y = z ∧
        ZFSet.pair x y ∈ R ∧ ZFSet.pair (ZFSet.pair x (real t)) y ∈ g := by
  have hd : Definable M fun v : Env 1 =>
      ∃ x ∈ A, ∃ w ∈ family (reals M), ∃ y ∈ A,
        ZFSet.pair (ZFSet.pair x w) y = v 0 ∧ ZFSet.pair x y ∈ R := by
    apply Tower.bex h (Term.param ha)
    apply Tower.bex h (Term.param (reals_mem h))
    apply Tower.bex h (Term.param ha)
    let x := (first M 1).weaken.weaken
    let w := (first M 2).weaken
    let y := first M 3
    exact (((x.pair w h).pair y h).eq (first M 0).weaken.weaken.weaken).and
      ((Term.param hr).relation x y h)
  obtain ⟨B,hb,he⟩ := hd.separate h hg
  refine ⟨B,hb,fun z => (he z).trans ?_⟩
  constructor
  · rintro ⟨hz,x,hx,w,hw,y,hy,rfl,hxy⟩
    obtain ⟨t,ht,rfl⟩ := mem_family_iff.mp hw
    exact ⟨x,hx,t,ht,y,hy,rfl,hxy,hz⟩
  · rintro ⟨x,hx,t,ht,y,hy,rfl,hxy,hz⟩
    exact ⟨hz,x,hx,_,mem_family.mpr ht,y,hy,rfl,hxy⟩

/-- Edges are adjacent exactly when the first ends at the starting
point of the second. -/
theorem links (h : TransitiveZF M) {B : V} (hb : B ∈ M) :
    ∃ T ∈ M, ∀ x w y u v z,
      ZFSet.pair (ZFSet.pair x w) y ∈ B → ZFSet.pair (ZFSet.pair u v) z ∈ B →
      (ZFSet.pair (ZFSet.pair (ZFSet.pair x w) y) (ZFSet.pair (ZFSet.pair u v) z) ∈ T ↔
        y = u) := by
  let E (a b : V) := ∃ q ∈ M, ∃ c ∈ M, ∃ t ∈ M, ∃ d ∈ M,
    ZFSet.pair q c = a ∧ ZFSet.pair (ZFSet.pair c t) d = b
  have hd : Definable M (fun v : Env 2 => E (v 0) (v 1)) := by
    unfold E
    apply Hierarchy.exValue
    apply Hierarchy.exValue
    apply Hierarchy.exValue
    apply Hierarchy.exValue
    let q := (first M 2).weaken.weaken.weaken
    let c := (first M 3).weaken.weaken
    let t := (first M 4).weaken
    let d := first M 5
    exact ((q.pair c h).eq (Term.var M (4 : Fin 6))).and
      (((c.pair t h).pair d h).eq (Term.var M (5 : Fin 6)))
  obtain ⟨T,ht,he⟩ := relation_set h hb hb (R := E) hd
  refine ⟨T,ht,fun x w y u v z hy hz => ?_⟩
  rw [he]
  constructor
  · rintro ⟨a,_,b,_,⟨q,_,c,_,t,_,d,_,rfl,rfl⟩,e⟩
    simp only [ZFSet.pair_inj] at e
    exact e.1.2.symm.trans e.2.1.1
  · rintro rfl
    have inside {p q : V} (hp : ZFSet.pair p q ∈ M) : p ∈ M ∧ q ∈ M := by
      have hm : ({p,q} : V) ∈ M := h.transitive hp (ZFSet.mem_pair.mpr (Or.inr rfl))
      exact ⟨h.transitive hm (ZFSet.mem_pair.mpr (Or.inl rfl)),
        h.transitive hm (ZFSet.mem_pair.mpr (Or.inr rfl))⟩
    obtain ⟨hq,hc⟩ := inside (h.transitive hb hy)
    obtain ⟨hp,hd'⟩ := inside (h.transitive hb hz)
    exact ⟨_,hy,_,hz,⟨_,hq,_,hc,_,(inside hp).2,_,hd',rfl,rfl⟩,rfl⟩

theorem path (h : TransitiveZF M) (hc : DependentChoice M)
    (ha : A ∈ M) (hr : R ∈ M) (hg : g ∈ M)
    (hp : ∀ x ∈ A, ∃ X ∈ reals M, usable A R g x (real X)) {a : V} (hx : a ∈ A) :
    ∃ (s : ℕ → V) (r : ℕ → Set ℕ), omegaGraph (fun i => real (r i)) ∈ M ∧ s 0 = a ∧
      (∀ i, s i ∈ A) ∧ ∀ i, ZFSet.pair (s i) (s (i+1)) ∈ R ∧
        ZFSet.pair (ZFSet.pair (s i) (real (r i))) (s (i+1)) ∈ g := by
  obtain ⟨B,hb,he⟩ := nodes h ha hr hg
  obtain ⟨T,ht,hl⟩ := links h hb
  have start (x : V) (hm : x ∈ A) : ∃ t y, ZFSet.pair (ZFSet.pair x t) y ∈ B := by
    obtain ⟨r,hw,y,hy,hxy,hg'⟩ := hp x hm
    exact ⟨_,_,(he _).mpr ⟨x,hm,r,hw,y,hy,rfl,hxy,hg'⟩⟩
  have hs : Serial B T := by
    intro b hm
    obtain ⟨x,_,r,_,y,hy,rfl,_⟩ := (he _).mp hm
    obtain ⟨t,z,hz⟩ := start y hy
    exact ⟨_,hz,(hl _ _ _ _ _ _ hm hz).mpr rfl⟩
  obtain ⟨w,y,hy⟩ := start a hx
  obtain ⟨u,hu,h0,hm,hstep⟩ := hc B hb T ht hs _ hy
  choose s hs r _ t _ eq er eg using fun i => (he _).mp (hm i)
  have seq : omegaGraph (fun i => ZFSet.pair (ZFSet.pair (s i) (real (r i))) (t i)) ∈ M := by
    rwa [show (fun i => ZFSet.pair (ZFSet.pair (s i) (real (r i))) (t i)) = u from funext eq]
  have htag := (Site.Path.projections h (Site.Path.projections h seq).1).2
  have hstart := (ZFSet.pair_inj.mp (ZFSet.pair_inj.mp ((eq 0).trans h0)).1).1
  refine ⟨s,r,htag,hstart,hs,fun i => ?_⟩
  have hnext : t i = s (i+1) := by
    have hpair (j) : ZFSet.pair (ZFSet.pair (s j) (real (r j))) (t j) ∈ B :=
      (eq j).symm ▸ hm j
    apply (hl _ _ _ _ _ _ (hpair i) (hpair (i+1))).mp
    rw [eq,eq]
    exact hstep i
  rw [← hnext]
  exact ⟨er i,eg i⟩

end DCRoute

theorem Tagged.descend_dc (ht : Tagged M) (h : TransitiveZF M) (hn : TransitiveZF N)
    (sub : M ⊆ N) (he : reals M = reals N) (hc : DependentChoice N) :
    DependentChoice M := by
  intro A ha R hr hs a hx
  obtain ⟨g,hg,hu,hp⟩ := ht A ha R hr hs
  rw [he] at hp
  obtain ⟨s,r,hgr,h0,hm,hstep⟩ := DCRoute.path hn hc (sub ha) (sub hr) (sub hg) hp hx
  have hr' := (arrays_iff h hn he r).mpr hgr
  exact ⟨s,replay h hg hu hr' (h.transitive ha (hm 0)) (fun i => (hstep i).2),
    h0,hm,fun i => (hstep i).1⟩

theorem Cover.descend_dc (ht : Cover M) (h : TransitiveZF M) (hn : TransitiveZF N)
    (sub : M ⊆ N) (he : reals M = reals N) (hc : DependentChoice N) :
    DependentChoice M :=
  (ht.tagged h).descend_dc h hn sub he hc

end Idempotent_Ultrafilters.Universe
