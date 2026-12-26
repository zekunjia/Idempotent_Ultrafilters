module

public import Idempotent_Ultrafilters.InaccessibleCut
public import Idempotent_Ultrafilters.UniverseChoicePicks

/-!
# Small families of witnesses for collapse conditions

Choose one witness in the inner universe whenever a fiber is inhabited.
Closure under partial functions on an inner index set places the graph
in the inner universe. The ordinal part of a transitive container then
bounds the coordinates of all its values simultaneously.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.InaccessibleCut.Reflection

open ForcingName Collapse

variable {M D : Set V} {K A R d a b : V}

/-- A partial selector with prescribed small domain and inner range. -/
theorem select (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (hd : d ∈ M) (he : ∀ y, y ∈ d ↔ y ∈ D) (hr : R ∈ M) (ha : A ∈ D) :
    ∃ g ∈ D, ∀ x ∈ A, (∃ y ∈ d, ZFSet.pair x y ∈ R) →
      ∃ y ∈ d, ZFSet.pair x y ∈ R ∧ ZFSet.pair x y ∈ g := by
  obtain ⟨f,hf,hu,hpick⟩ := hc.picks h d hd
  let P (x y : V) := ZFSet.pair x y ∈ R ∧ applyGraph f (successors d R x) = y
  have test : Definable M (fun v : Env 2 => P (v 0) (v 1)) := by
    have x := first M 1
    have y := Term.var M (1 : Fin 2)
    exact ((Term.param hr).relation x y h).and
      (((Term.param hf).app (successors_definable h hd hr x) h (fun _ _ => hu)).eq y)
  obtain ⟨g,hg,hg'⟩ := relation_set h (e.part ha) hd (R := P) test
  have law (x y : V) : ZFSet.pair x y ∈ g ↔ x ∈ A ∧ y ∈ d ∧ P x y := by
    rw [hg']
    constructor
    · rintro ⟨u,hu,v,hv,p,eq⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
      exact ⟨hu,hv,p⟩
    · exact fun ⟨hx,hy,p⟩ => ⟨x,hx,y,hy,p,rfl⟩
  have funG : Functional g := by
    intro x y z hy hz
    exact ((law x y).mp hy).2.2.2.symm.trans ((law x z).mp hz).2.2.2
  have small : g ∈ D := by
    apply e.closed _ ha g hg funG
    intro z hz
    obtain ⟨x,hx,y,hy,_,eq⟩ := (hg' _).mp hz
    exact ⟨x,hx,y,(he _).mp hy,eq.symm⟩
  refine ⟨g,small,?_⟩
  rintro x hx ⟨y,hy,edge⟩
  let u := successors d R x
  have hm : u ∈ M := successors_mem h hd hr (h.transitive (e.part ha) hx)
  have hne : ∃ y, y ∈ u := ⟨y,mem_successors.mpr ⟨hy,edge⟩⟩
  have hv := hpick u hm (fun _ ht => (mem_successors.mp ht).1) hne
  obtain ⟨hy',edge'⟩ := mem_successors.mp hv
  exact ⟨_,hy',edge',(law _ _).mpr ⟨hx,hy',edge',rfl⟩⟩

def Below (K b y : V) : Prop :=
  (∀ z ∈ y, Row K z → Row b z) ∧ (y.IsOrdinal → y ∈ b)

def Answers (K d R b x : V) : Prop :=
  (∃ y ∈ d, ZFSet.pair x y ∈ R) → ∃ y ∈ d, ZFSet.pair x y ∈ R ∧ Below K b y

def Step (M : Set V) (K d R a b : V) : Prop :=
  a ∈ b ∧ ∀ p ∈ M, FiniteV p → Functional p → (∀ z ∈ p, Row a z) →
    ∀ i ∈ ZFSet.omega, Answers K d R b (ZFSet.pair p i)

theorem row_test (h : TransitiveZF M) {k : ℕ} {a z : Env k → V}
    (ha : Term M a) (hz : Term M z) : Definable M (fun v => Row (a v) (z v)) := by
  unfold Row
  apply Tower.bex h ha
  apply Tower.bex h (Term.param h.infinity)
  have X := (first M k).weaken
  apply Tower.bex h X
  exact ((X.weaken.pair (first M (k+1)).weaken h).pair (first M (k+2)) h).eq
    hz.weaken.weaken.weaken

theorem below_test (h : TransitiveZF M) (hk : K ∈ M) {k : ℕ} {b y : Env k → V}
    (hb : Term M b) (hy : Term M y) : Definable M (fun v => Below K (b v) (y v)) := by
  unfold Below
  apply Definable.and
  · apply Tower.ball h hy
    exact (row_def h hk (first M k)).imp (row_test h hb.weaken (first M k))
  exact (Hierarchy.ordinal_def h hy).imp (hy.mem hb)

theorem answers_test (h : TransitiveZF M) (hk : K ∈ M) (hd : d ∈ M) (hr : R ∈ M)
    {k : ℕ} {b x : Env k → V} (hb : Term M b) (hx : Term M x) :
    Definable M (fun v => Answers K d R (b v) (x v)) := by
  have pair := (Term.param hr).relation hx.weaken (first M k) h
  unfold Answers
  apply Definable.imp
  · apply Tower.bex h (Term.param hd)
    exact pair
  apply Tower.bex h (Term.param hd)
  exact pair.and (below_test h hk hb.weaken (first M k))

theorem step_test (h : TransitiveZF M) (hk : K ∈ M) (hd : d ∈ M) (hr : R ∈ M)
    {k : ℕ} {a b : Env k → V} (ha : Term M a) (hb : Term M b) :
    Definable M (fun v => Step M K d R (a v) (b v)) := by
  unfold Step
  apply (ha.mem hb).and
  apply Hierarchy.allValue
  have p := first M k
  apply (finiteV_def h p).imp
  apply (functional_def h p).imp
  apply Definable.imp
  · apply Tower.ball h p
    exact row_test h ha.weaken.weaken (first M (k+1))
  apply Tower.ball h (Term.param h.infinity)
  exact answers_test h hk hd hr hb.weaken.weaken (p.weaken.pair (first M (k+1)) h)

theorem components {T x y : V} (ht : T.IsTransitive) (e : ZFSet.pair x y ∈ T) :
    x ∈ T ∧ y ∈ T := by
  have hxy : ({x,y} : V) ∈ T :=
    ht.subset_of_mem e (ZFSet.mem_pair.mpr (Or.inr rfl))
  exact ⟨ht.subset_of_mem hxy (ZFSet.mem_pair.mpr (Or.inl rfl)),
    ht.subset_of_mem hxy (ZFSet.mem_pair.mpr (Or.inr rfl))⟩

theorem serial (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (hd : d ∈ M) (he : ∀ y, y ∈ d ↔ y ∈ D) (hr : R ∈ M) (ha : a ∈ K) :
    ∃ b ∈ K, Step M K d R a b := by
  obtain ⟨ham,hao⟩ := (e.ordinals a).mp ha
  obtain ⟨P,hp,points⟩ := carrier e.core ham
  obtain ⟨A,hA,hbound⟩ := Fusion.bound e.core hp e.core.infinity
  obtain ⟨g,hg,choose⟩ := select e h hc hd he hr hA
  obtain ⟨T,ht,hag,hgt,trans⟩ := transitive_container e.core ham hg
  have tr : T.IsTransitive := fun z hz _ hw => trans z hz _ hw
  have ho : (Hierarchy.ordinalPart T).IsOrdinal := by
    apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
    refine ⟨?_,fun _ hy => (Hierarchy.mem_ordinalPart.mp hy).2⟩
    intro y hy z hz
    obtain ⟨ey,oy⟩ := Hierarchy.mem_ordinalPart.mp hy
    exact Hierarchy.mem_ordinalPart.mpr ⟨tr.subset_of_mem ey hz,oy.mem hz⟩
  refine ⟨_,(e.ordinals _).mpr ⟨Hierarchy.ordinalPart_mem e.core ht,ho⟩,
    Hierarchy.mem_ordinalPart.mpr ⟨hag,hao⟩,?_⟩
  intro p _ fin func rows i hi hex
  have hpp : p ∈ P := (points p).mpr ⟨⟨p,fin,func,rows⟩,rfl⟩
  obtain ⟨y,hy,edge,v⟩ := choose _ (hbound _ hpp _ hi) hex
  have hyt := (components tr (tr.subset_of_mem hgt v)).2
  refine ⟨y,hy,edge,?_,fun o => Hierarchy.mem_ordinalPart.mpr ⟨hyt,o⟩⟩
  rintro _ hz ⟨X,hx,j,hj,u,hu,rfl⟩
  have hxt := (components tr (components tr (tr.subset_of_mem hyt hz)).1).1
  exact ⟨X,Hierarchy.mem_ordinalPart.mpr ⟨hxt,e.ordinal.mem hx⟩,j,hj,u,hu,rfl⟩

end Idempotent_Ultrafilters.Universe.InaccessibleCut.Reflection
