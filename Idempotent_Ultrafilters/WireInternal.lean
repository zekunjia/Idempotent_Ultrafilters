module

public import Idempotent_Ultrafilters.WirePair
public import Idempotent_Ultrafilters.UniverseReplay
public import Idempotent_Ultrafilters.UniverseTrackDiagonal

/-!
# Replaying and inverting a wire machine in a larger universe

We tabulate both components of the transition in the ground universe.
In a larger model the same tables suffice to construct the entire state
and output graphs, and, given injectivity, to recover the input graph.
No absoluteness of the formula defining the machine is assumed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Wire.Machine

open ForcingName

variable {M N : Set V} {P : Type} [Preorder P] {X : V} {S : Site M P}

private theorem table (h : TransitiveZF M) (hx : X ∈ M) {Y : V} (hy : Y ∈ M)
    (F : P → V → V) (R : V → V → V → Prop)
    (hd : ∀ {k} {a b c : Env k → V}, Term M a → Term M b → Term M c →
      Definable M (fun v => R (a v) (b v) (c v)))
    (spec : ∀ p x, x ∈ X → F p x ∈ Y ∧ ∀ y ∈ Y, R (S.code p) x y ↔ F p x = y) :
    ∃ g ∈ M, Functional g ∧ ∀ p x, x ∈ X →
      ZFSet.pair (ZFSet.pair (S.code p) x) (F p x) ∈ g := by
  obtain ⟨W,hw,ew⟩ := cross_mem h S.inside hx
  let D (w y : V) := ∃ u ∈ S.carrier, ∃ x ∈ X, ZFSet.pair u x = w ∧ R u x y
  have defn : Definable M (fun v : Env 2 => D (v 0) (v 1)) := by
    apply Tower.bex h (Term.param S.inside)
    apply Tower.bex h (Term.param hx)
    have u := (first M 2).weaken
    have x := first M 3
    exact ((u.pair x h).eq (first M 1).weaken.weaken).and
      (hd u x (first M 0).weaken.weaken.weaken)
  obtain ⟨g,hg,eg⟩ := relation_set h hw hy (R := D) defn
  have hit (w y : V) (he : ZFSet.pair w y ∈ g) :
      ∃ p x, x ∈ X ∧ ZFSet.pair (S.code p) x = w ∧ F p x = y := by
    obtain ⟨z,_,a,ha,⟨u,hu,x,hx',e,r⟩,ep⟩ := (eg _).mp he
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp ep
    obtain ⟨p,rfl⟩ := (S.elements _).mp hu
    exact ⟨p,x,hx',e,((spec p x hx').2 _ ha).mp r⟩
  refine ⟨g,hg,?_,?_⟩
  · intro w y z p q
    obtain ⟨i,x,_,rfl,rfl⟩ := hit w y p
    obtain ⟨j,b,_,e,rfl⟩ := hit _ z q
    obtain ⟨e',rfl⟩ := ZFSet.pair_inj.mp e
    rw [S.inj e']
  · intro p x hx'
    obtain ⟨hy',law⟩ := spec p x hx'
    exact (eg _).mpr ⟨_,(ew _).mpr ⟨_,S.point p,_,hx',rfl⟩,_,hy',
      ⟨_,S.point p,_,hx',rfl,(law _ hy').mpr rfl⟩,rfl⟩

variable (L : Machine S X)

theorem next_table (h : TransitiveZF M) (hx : X ∈ M) :
    ∃ g ∈ M, Functional g ∧ ∀ p x, x ∈ X →
      ZFSet.pair (ZFSet.pair (S.code p) x) (S.code (L.next p x)) ∈ g := by
  refine table (S := S) h hx S.inside (fun p x => S.code (L.next p x))
    (fun u x z => ∃ y ∈ X, L.test u x y z) ?_ ?_
  · intro k u x z hu ht hz
    apply Tower.bex h (Term.param hx)
    exact L.definable hu.weaken ht.weaken (first M k) hz.weaken
  · intro p x ht
    refine ⟨S.point _,fun z hz => ?_⟩
    obtain ⟨q,rfl⟩ := (S.elements _).mp hz
    constructor
    · rintro ⟨y,hy,e⟩
      exact congrArg S.code ((L.law _ _ _ _ ht hy).mp e).2
    · intro e
      have hy := L.stays p x ht
      exact ⟨_,hy,(L.law _ _ _ _ ht hy).mpr ⟨rfl,S.inj e⟩⟩

theorem emit_table (h : TransitiveZF M) (hx : X ∈ M) :
    ∃ g ∈ M, Functional g ∧ ∀ p x, x ∈ X →
      ZFSet.pair (ZFSet.pair (S.code p) x) (L.emit p x) ∈ g := by
  refine table (S := S) h hx hx L.emit
    (fun u x y => ∃ z ∈ S.carrier, L.test u x y z) ?_ ?_
  · intro k u x y hu ht hy
    apply Tower.bex h (Term.param S.inside)
    exact L.definable hu.weaken ht.weaken hy.weaken (first M k)
  · intro p x ht
    refine ⟨L.stays p x ht,fun y hy => ?_⟩
    constructor
    · rintro ⟨z,hz,e⟩
      obtain ⟨q,rfl⟩ := (S.elements _).mp hz
      exact ((L.law _ _ _ _ ht hy).mp e).1
    · exact fun e => ⟨_,S.point (L.next p x),(L.law _ _ _ _ ht hy).mpr ⟨e,rfl⟩⟩

theorem internal (h : TransitiveZF M) (hx : X ∈ M) (hn : TransitiveZF N) (sub : M ⊆ N)
    (p : P) {f : ℕ → V} (hf : ∀ i, f i ∈ X) (hm : omegaGraph f ∈ N) :
    omegaGraph (fun i => S.code (L.state p f i)) ∈ N ∧ omegaGraph (L.output p f) ∈ N := by
  obtain ⟨g,hg,hu,eg⟩ := L.next_table h hx
  have hs : omegaGraph (fun i => S.code (L.state p f i)) ∈ N := by
    apply Replay.sequence hn (sub hg) hu hm
    · exact sub (S.internal h p)
    · intro i
      rw [state]
      exact eg _ _ (hf i)
  refine ⟨hs,omegaGraph_of_term hn ?_⟩
  obtain ⟨r,hr,hr',er⟩ := L.emit_table h hx
  have i := (first N 0).num hn
  have a := Diagonal.term hn hs i
  have b := Diagonal.term hn hm i
  have t := (Term.param (sub hr)).app (a.pair b hn) hn (fun _ _ => hr')
  have eval (j : ℕ) :
      applyGraph r (ZFSet.pair (S.code (L.state p f j)) (f j)) = L.output p f j :=
    hr'.apply_eq (er _ _ (hf j))
  simpa only [eval] using t

theorem inverse (h : TransitiveZF M) (hx : X ∈ M) (hn : TransitiveZF N) (sub : M ⊆ N)
    (p : P) {f : ℕ → V} (hf : ∀ i, f i ∈ X) (hm : omegaGraph (L.output p f) ∈ N)
    (hs : omegaGraph (fun i => S.code (L.state p f i)) ∈ N)
    (hj : ∀ p, Function.Injective (L.emit p)) : omegaGraph f ∈ N := by
  obtain ⟨r,hr,hr',er⟩ := L.emit_table h hx
  apply omegaGraph_of_term hn
  apply Term.of_graph (fun _ _ => sub (h.transitive hx (hf _)))
  have i := ((first N 0).num hn).lift
  have a := Diagonal.term hn hs i
  have c := Diagonal.term hn hm i
  have x := first N 1
  apply ((x.mem (Term.param (sub hx))).and
    ((Term.param (sub hr)).relation (a.pair x hn) c hn)).congr
  intro v _
  let j := num (drop v 0)
  change v 0 ∈ X ∧ ZFSet.pair (ZFSet.pair (S.code (L.state p f j)) (v 0))
    (L.output p f j) ∈ r ↔ v 0 = f j
  constructor
  · rintro ⟨hx',e⟩
    exact hj _ (hr' (er _ _ hx') e)
  · intro e
    rw [e]
    exact ⟨hf j,er _ _ (hf j)⟩

end Idempotent_Ultrafilters.Universe.Wire.Machine
