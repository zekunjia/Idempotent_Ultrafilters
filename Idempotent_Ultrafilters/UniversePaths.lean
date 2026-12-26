module

public import Idempotent_Ultrafilters.RelationAbsolute
public import Idempotent_Ultrafilters.RawGather
public import Idempotent_Ultrafilters.UniverseChoice

/-!
# Absoluteness of paths in a set-sized directed graph

Consider the vertices which belong to no internal serial subgraph.
This is an internal set, closed under forward edges. The reverse
relation restricted to it is internally well-founded, since any
counterexample to minimality would itself be a serial subgraph.
Absoluteness of well-foundedness rules out an external path starting
there. Dependent choice is needed only to follow an internal serial
subgraph once one has been found.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {W L x y : V}

/-- Membership in an internal serial subgraph, without any restriction
on the starting vertex and allowing loops and repeated vertices. -/
def Live (M : Set V) (W L x : V) :=
  ∃ B ∈ M, x ∈ B ∧ ∀ a ∈ B, a ∈ W ∧ ∃ b ∈ B, ZFSet.pair a b ∈ L

theorem live_def (h : TransitiveZF M) (hw : W ∈ M) (hl : L ∈ M)
    {k : ℕ} {u : Env k → V} (hu : Term M u) :
    Definable M fun v => Live M W L (u v) := by
  unfold Live
  apply Hierarchy.exValue
  have b := first M k
  apply (hu.weaken.mem b).and
  apply Tower.ball h b
  have a := first M (k+1)
  apply (a.mem (Term.param hw)).and
  apply Tower.bex h b.weaken
  exact (Term.param hl).relation a.weaken (first M (k+2)) h

theorem Live.prepend (hy : Live M W L y) (h : TransitiveZF M) (hw : W ∈ M)
    (hx : x ∈ W) (e : ZFSet.pair x y ∈ L) : Live M W L x := by
  obtain ⟨B,hb,hby,hb'⟩ := hy
  refine ⟨_,insert_mem h (h.transitive hw hx) hb,ZFSet.mem_insert _ _,?_⟩
  intro a ha
  rcases ZFSet.mem_insert_iff.mp ha with rfl | ha
  · exact ⟨hx,y,ZFSet.mem_insert_of_mem _ hby,e⟩
  · obtain ⟨ha',b,hb'',he⟩ := hb' _ ha
    exact ⟨ha',b,ZFSet.mem_insert_of_mem _ hb'',he⟩

theorem Live.path (hx : Live M W L x) (dc : DependentChoice M) (hl : L ∈ M) :
    HasPath M W L x := by
  obtain ⟨B,hb,hx',hb'⟩ := hx
  obtain ⟨g,hg,hs,hv,he⟩ := dc B hb L hl (fun a ha => (hb' a ha).2) x hx'
  exact ⟨g,hg,hs,fun i => (hb' _ (hv i)).1,he⟩

theorem live_of_path (h : TransitiveZF M) (hw : W ∈ M) (hl : L ∈ M)
    {f : ℕ → V} (hf : ∀ n, f n ∈ W) (he : ∀ n, ZFSet.pair (f n) (f (n+1)) ∈ L) :
    Live M W L (f 0) := by
  obtain ⟨A,ha,ha'⟩ := (live_def h hw hl (first M 0)).neg.separate h hw
  have sub : A ⊆ W := fun _ h => ((ha' _).mp h).1
  obtain ⟨R,hr,hr'⟩ := relation_set h ha ha (R := fun y x => ZFSet.pair x y ∈ L)
    ((Term.param hl).relation (first M 0).weaken (first M 1) h)
  have rev (x y) (hx : x ∈ A) (hy : y ∈ A) :
      ZFSet.pair y x ∈ R ↔ ZFSet.pair x y ∈ L := by
    rw [hr']
    constructor
    · rintro ⟨u,_,v,_,hvu,hp⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp hp
      exact hvu
    · exact fun e => ⟨y,hy,x,hx,e,rfl⟩
  have wf (B) (hb : B ∈ M) (ba : B ⊆ A) (ne : ∃ z, z ∈ B) :
      ∃ z ∈ B, ∀ w ∈ B, ZFSet.pair w z ∉ R := by
    obtain ⟨x,hx⟩ := ne
    by_contra hn
    push Not at hn
    apply ((ha' x).mp (ba hx)).2
    refine ⟨B,hb,hx,fun z hz => ?_⟩
    obtain ⟨w,hw',hwz⟩ := hn z hz
    exact ⟨sub (ba hz),w,hw',(rev _ _ (ba hz) (ba hw')).mp hwz⟩
  by_contra hn
  have trapped (i : ℕ) : f i ∈ A := by
    induction i with
    | zero => exact (ha' _).mpr ⟨hf _,hn⟩
    | succ i ih =>
      exact (ha' _).mpr ⟨hf _,fun e => ((ha' _).mp ih).2 (e.prepend h hw (hf i) (he i))⟩
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := external_minimal h ha hr wf (Set.range f)
    (by rintro _ ⟨i,rfl⟩; exact trapped i) (Set.range_nonempty _)
  exact hi _ ⟨i+1,rfl⟩ ((rev _ _ (trapped i) (trapped (i+1))).mpr (he i))

theorem internal_path (h : TransitiveZF M) (dc : DependentChoice M) (hw : W ∈ M) (hl : L ∈ M)
    {f : ℕ → V} (hf : ∀ n, f n ∈ W) (he : ∀ n, ZFSet.pair (f n) (f (n+1)) ∈ L) :
    HasPath M W L (f 0) :=
  (live_of_path h hw hl hf he).path dc hl

theorem internal_path_of_definable (h : TransitiveZF M) (dc : DependentChoice M)
    (hw : W ∈ M) {R : V → V → Prop}
    (hr : Definable M fun v : Env 2 => R (v 0) (v 1))
    {f : ℕ → V} (hf : ∀ n, f n ∈ W) (he : ∀ n, R (f n) (f (n+1))) :
    ∃ g : ℕ → V, omegaGraph g ∈ M ∧ g 0 = f 0 ∧
      (∀ n, g n ∈ W) ∧ ∀ n, R (g n) (g (n+1)) := by
  obtain ⟨L,hl,hl'⟩ := relation_set h hw hw hr
  obtain ⟨g,hg,h0,hg',he'⟩ := internal_path h dc hw hl hf
    (fun i => (hl' _).mpr ⟨_,hf i,_,hf (i+1),he i,rfl⟩)
  refine ⟨g,hg,h0,hg',fun i => ?_⟩
  obtain ⟨u,_,v,_,huv,hp⟩ := (hl' _).mp (he' i)
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp hp
  exact huv

end Idempotent_Ultrafilters.Universe
