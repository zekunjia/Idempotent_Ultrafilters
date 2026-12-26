module

public import Idempotent_Ultrafilters.SeedOrderUnion
public import Idempotent_Ultrafilters.UniverseWellOrder
public import Idempotent_Ultrafilters.RawGather
public import Idempotent_Ultrafilters.RawOrdinals

/-!
# An internal well-order for any set of finite ordinal trees

A transitive container supplies all subtrees needed in the construction.
The order on its ordinal members and the operation adjoining pairs both
have internal graphs. Iteration over the natural numbers and union produce
a single internal relation, which we restrict to the requested set.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {W T : V}

namespace SeedOrder

variable {k : ℕ} {r x y : Env k → V} {B : V}

def Encoded (r x y : V) := ZFSet.pair x y ∈ r

theorem initial_def (h : TransitiveZF M) (ht : T ∈ M) (hx : Term M x) (hy : Term M y) :
    Definable M (fun v => Initial T (x v) (y v)) :=
  (hx.mem (Term.param ht)).and ((hy.mem (Term.param ht)).and
    ((Hierarchy.ordinal_def h hx).and ((Hierarchy.ordinal_def h hy).and
      ((hx.eq hy).or (hx.mem hy)))))

theorem fresh_def (h : TransitiveZF M) (ht : T ∈ M) (hr : Term M r) (hx : Term M x) :
    Definable M (fun v => Fresh T (Encoded (r v)) (x v)) := by
  unfold Fresh
  apply (hx.mem (Term.param ht)).and
  apply (hr.relation hx hx h).neg.and
  apply Tower.bex h (Term.param ht)
  apply Tower.bex h (Term.param ht)
  let a := (first M k).weaken
  let b := first M (k+1)
  exact (hx.weaken.weaken.eq (a.pair b h)).and
    ((hr.weaken.weaken.relation a a h).and (hr.weaken.weaken.relation b b h))

theorem lex_def (h : TransitiveZF M) (ht : T ∈ M) (hr : Term M r)
    (hx : Term M x) (hy : Term M y) :
    Definable M (fun v => Lex T (Encoded (r v)) (x v) (y v)) := by
  unfold Lex
  apply Tower.bex h (Term.param ht)
  apply Tower.bex h (Term.param ht)
  apply Tower.bex h (Term.param ht)
  apply Tower.bex h (Term.param ht)
  let a := (first M k).weaken.weaken.weaken
  let b := (first M (k+1)).weaken.weaken
  let c := (first M (k+2)).weaken
  let d := first M (k+3)
  let w := hr.weaken.weaken.weaken.weaken
  exact (hx.weaken.weaken.weaken.weaken.eq (a.pair b h)).and
    ((hy.weaken.weaken.weaken.weaken.eq (c.pair d h)).and
      ((w.relation a c h).and ((a.eq c).imp (w.relation b d h))))

theorem next_def (h : TransitiveZF M) (ht : T ∈ M) (hr : Term M r)
    (hx : Term M x) (hy : Term M y) :
    Definable M (fun v => Next T (Encoded (r v)) (x v) (y v)) :=
  (hr.relation hx hy h).or ((fresh_def h ht hr hy).and
    ((hr.relation hx hx h).or ((fresh_def h ht hr hx).and (lex_def h ht hr hx hy))))

def code (T B : V) (R : Rel) : V := ZFSet.sep
  (fun z => ∃ x ∈ T, ∃ y ∈ T, ZFSet.pair x y = z ∧ R x y) B

theorem decode (hb : ∀ x ∈ T, ∀ y ∈ T, ZFSet.pair x y ∈ B) {R : Rel} (ho : Ordered T R) :
    Encoded (code T B R) = R := by
  funext a b
  apply propext
  rw [Encoded,code,ZFSet.mem_sep]
  constructor
  · rintro ⟨_,x,_,y,_,e,d⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact d
  · intro e
    obtain ⟨ha,he⟩ := ho.inside e
    exact ⟨hb _ ha _ he,a,ha,b,he,rfl,e⟩

theorem code_initial (h : TransitiveZF M) (ht : T ∈ M) (hb : B ∈ M) :
    code T B (Initial T) ∈ M := by
  have hp : Definable M (fun v : Env 1 => ∃ x ∈ T, ∃ y ∈ T,
      ZFSet.pair x y = v 0 ∧ Initial T x y) := by
    apply Tower.bex h (Term.param ht)
    apply Tower.bex h (Term.param ht)
    let a := (first M 1).weaken
    let b := first M 2
    exact ((a.pair b h).eq (first M 0).weaken.weaken).and (initial_def h ht a b)
  obtain ⟨L,hl,he⟩ := hp.separate h hb
  have eq : L = code T B (Initial T) := by
    apply ZFSet.ext
    intro z
    rw [he,code,ZFSet.mem_sep]
  rwa [← eq]

def advance (T B r : V) := code T B (Next T (Encoded r))

theorem advance_map (h : TransitiveZF M) (ht : T ∈ M) (hb : B ∈ M) :
    Endomap M (advance T B) := by
  intro k r hr
  apply WellOrdering.restrictTerm h hb
    (fun v z => ∃ a ∈ T, ∃ b ∈ T, ZFSet.pair a b = z ∧ Next T (Encoded (r v)) a b)
  apply Tower.bex h (Term.param ht)
  apply Tower.bex h (Term.param ht)
  let a := (first M (k+1)).weaken
  let b := first M (k+2)
  exact ((a.pair b h).eq (first M k).weaken.weaken).and
    (next_def h ht hr.weaken.weaken.weaken a b)

theorem whole_mem (h : TransitiveZF M) (ht : T ∈ M) :
    ∃ L ∈ M, ∀ x y, ZFSet.pair x y ∈ L ↔ Whole T x y := by
  obtain ⟨B,hb,hbound⟩ := Fusion.bound h ht ht
  let s (n : ℕ) := code T B (stage T n)
  have eq (n) : Encoded (s n) = stage T n := decode hbound (ordered T n)
  have step (n : ℕ) : s (n+1) = advance T B (s n) := by
    rw [advance,eq]
    rfl
  have hs := orbit_mem h (advance_map h ht hb) (code_initial h ht hb) (s := s) rfl step
  refine ⟨_,h.unions _ (Fusion.range_mem h hs),fun x y => ?_⟩
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hu
    exact ⟨n,by rw [← eq]; exact he⟩
  · rintro ⟨n,he⟩
    rw [← eq] at he
    exact ⟨_,ZFSet.mem_range.mpr ⟨n,rfl⟩,he⟩

end SeedOrder

theorem pure_order (h : TransitiveZF M) {W : V} (hw : W ∈ M) (hp : ∀ w ∈ W, PureSeed w) :
    ∃ L ∈ M, IndexOrder M W L := by
  obtain ⟨T,ht,hw',_,htr⟩ := transitive_container h hw hw
  obtain ⟨K,hk,he⟩ := SeedOrder.whole_mem h ht
  obtain ⟨L,hl,hd⟩ := relation_set h hw hw (R := SeedOrder.Encoded K)
    ((Term.param hk).relation (first M 1) (first M 0).weaken h)
  have test (x) (hx : x ∈ W) (y) (hy : y ∈ W) :
      ZFSet.pair x y ∈ L ↔ SeedOrder.Whole T x y := by
    rw [hd,← he]
    constructor
    · rintro ⟨a,_,b,_,hr,eq⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
      exact hr
    · exact fun e => ⟨x,hx,y,hy,e,rfl⟩
  have ho := SeedOrder.whole T
  refine ⟨L,hl,?_,?_,?_⟩
  · intro x hx y hy e d
    exact ho.antisymm ((test x hx y hy).mp e) ((test y hy x hx).mp d)
  · intro x hx y hy z hz e d
    exact (test x hx z hz).mpr (ho.trans ((test x hx y hy).mp e) ((test y hy z hz).mp d))
  · intro B _ hs hn
    have diag (x) (hx : x ∈ B) := SeedOrder.contains htr (hp x (hs hx)) (htr _ hw' _ (hs hx))
    obtain ⟨x,hx,hm⟩ := ho.least {x | x ∈ B} diag hn
    exact ⟨x,hx,fun y hy => (test x (hs hx) y (hs hy)).mpr (hm y hy)⟩

end Idempotent_Ultrafilters.Universe
