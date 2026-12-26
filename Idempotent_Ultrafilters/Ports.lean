module

public import Idempotent_Ultrafilters.CutSmall

/-!
# Disjoint sequences of letters in a collapse row

A single internal graph lists pairwise disjoint infinite sequences, one
for each label. They can be retained by a larger universe even when the
allowed set of labels has shrunk. To obtain the graph, invert the covering
map of a well-ordered set using the least ordinal in each fiber.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N D : Set V} {X A K : V}

structure Ports (M : Set V) (X A : V) where
  graph : V
  inside : graph ∈ M
  fn : Functional graph
  port : V → ℕ → V
  mem : ∀ a ∈ A, ∀ n, port a n ∈ X
  atPort : ∀ a ∈ A, ∀ n, ZFSet.pair (ZFSet.pair a (nat n)) (port a n) ∈ graph
  inj : ∀ a ∈ A, ∀ b ∈ A, ∀ n m, port a n = port b m → a = b ∧ n = m

namespace Ports

variable (u : Ports M X A)

def restrict (sub : M ⊆ N) {B : V} (ba : B ⊆ A) : Ports N X B where
  graph := u.graph
  inside := sub u.inside
  fn := u.fn
  port := u.port
  mem := fun a ha => u.mem a (ba ha)
  atPort := fun a ha => u.atPort a (ba ha)
  inj := fun a ha b hb => u.inj a (ba ha) b (ba hb)

theorem port_term (h : TransitiveZF M) {k : ℕ} {a : Env k → V} {n : Env k → ℕ}
    (ha : Term M a) (hn : Number M n) (hval : ∀ v, (∀ i, v i ∈ M) → a v ∈ A) :
    Term M (fun v => u.port (a v) (n v)) := by
  apply Term.of_graph (fun v hv => pair_value_mem h u.inside (u.atPort _ (hval v hv) _))
  apply ((Term.param u.inside).relation (ha.pair hn h).weaken (first M k) h).congr
  intro v hv
  have e := u.atPort _ (hval (drop v) (fun _ => hv _)) (n (drop v))
  exact ⟨fun t => u.fn t e,fun t => t.symm ▸ e⟩

private theorem invert (h : TransitiveZF M) {W o f : V} (hw : W ∈ M) (ho : o ∈ M)
    (ord : o.IsOrdinal) (hf : f ∈ M)
    (cover : ∀ x ∈ W, ∃ i ∈ o, ZFSet.pair i x ∈ f) :
    ∃ g ∈ M, Functional g ∧ ∀ x ∈ W, applyGraph g x ∈ o ∧
      ZFSet.pair x (applyGraph g x) ∈ g ∧ ZFSet.pair (applyGraph g x) x ∈ f := by
  let R (x i : V) := ZFSet.pair i x ∈ f ∧ ∀ j ∈ i, ZFSet.pair j x ∉ f
  have defn : Definable M (fun v : Env 2 => R (v 0) (v 1)) := by
    have x := first M 1
    have i := (first M 0).weaken
    apply ((Term.param hf).relation i x h).and
    apply Tower.ball h i
    exact ((Term.param hf).relation (first M 2) x.weaken h).neg
  obtain ⟨g,hg,eg⟩ := relation_set h hw ho (R := R) defn
  have spec (x i : V) : ZFSet.pair x i ∈ g ↔ x ∈ W ∧ i ∈ o ∧ R x i := by
    rw [eg]
    constructor
    · rintro ⟨a,ha,b,hb,r,e⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      exact ⟨ha,hb,r⟩
    · exact fun e => ⟨x,e.1,i,e.2.1,e.2.2,rfl⟩
  have fn : Functional g := by
    intro x i j hi hj
    obtain ⟨_,hio,ri⟩ := (spec _ _).mp hi
    obtain ⟨_,hjo,rj⟩ := (spec _ _).mp hj
    rcases (ord.mem hio).mem_trichotomous (ord.mem hjo) with e|e|e
    · exact (rj.2 i e ri.1).elim
    · exact e
    · exact (ri.2 j e rj.1).elim
  refine ⟨g,hg,fn,fun x hx => ?_⟩
  have least (i : V) (hi : i ∈ o) (p : ZFSet.pair i x ∈ f) : ∃ j ∈ o, R x j := by
    induction i using ZFSet.inductionOn with
    | h i ih =>
      by_cases ex : ∃ j ∈ i, ZFSet.pair j x ∈ f
      · obtain ⟨j,hj,e⟩ := ex
        exact ih j hj (ord.mem_trans hj hi) e
      · exact ⟨i,hi,p,fun j hj e => ex ⟨j,hj,e⟩⟩
  obtain ⟨i,hi,pi⟩ := cover x hx
  obtain ⟨j,hj,rj⟩ := least i hi pi
  have hit := (spec _ _).mpr ⟨hx,hj,rj⟩
  rw [fn.apply_eq hit]
  exact ⟨hj,hit,rj.1⟩

end Ports

theorem InaccessibleCut.ports (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) {A a : V} (hA : A ∈ D) (ha : a ∈ K) :
    ∃ X ∈ K, X ∉ a ∧ Nonempty (Ports M X A) := by
  obtain ⟨W,hw,ew⟩ := cross_mem e.core hA e.core.infinity
  have pair (b : V) (hb : b ∈ A) (n : ℕ) : ZFSet.pair b (nat n) ∈ W :=
    (ew _).mpr ⟨b,hb,_,nat_mem_omega _,rfl⟩
  obtain ⟨L,hl,order⟩ := (e.core_choice h hc).wellOrder e.core hw
  obtain ⟨o,ho,ord,f,hf,hu,cover⟩ := order.ordinal_cover e.core hw hl
  obtain ⟨g,hg,fn,hit⟩ := Ports.invert e.core hw ho ord hf cover
  have large : ∃ X ∈ K, X ∉ a ∧ o ⊆ X := by
    by_cases lt : o ∈ a
    · exact ⟨a,ha,ZFSet.mem_irrefl _,(e.ordinal.mem ha).subset_of_mem lt⟩
    · exact ⟨o,(e.ordinals _).mpr ⟨ho,ord⟩,lt,fun _ hx => hx⟩
  obtain ⟨X,hx,ne,sub⟩ := large
  refine ⟨X,hx,ne,⟨g,e.part hg,fn,fun b n => applyGraph g (ZFSet.pair b (nat n)),
    fun b hb n => sub (hit _ (pair b hb n)).1,
    fun b hb n => (hit _ (pair b hb n)).2.1,?_⟩⟩
  intro b hb c hc' n m eq
  have left := (hit _ (pair b hb n)).2.2
  have right := (hit _ (pair c hc' m)).2.2
  rw [eq] at left
  obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.mp (hu left right)
  exact ⟨e₁,nat_inj e₂⟩

end Idempotent_Ultrafilters.Universe
