module

public import Idempotent_Ultrafilters.LeastBasis

/-!
# Countable enumerations ordered by end extension

A countable injective sequence indexed by a well-order can be represented
without naming its index ordinal: store the range and the strict order of
first occurrence. This presentation identifies sequences up to the unique
order isomorphism of their index sets. A smaller condition is stronger.
-/

@[expose] public section

open Set

namespace Idempotent_Ultrafilters.Enumeration

abbrev Real := Set ℕ

@[ext] structure Cond where
  carrier : Set Real
  before : Bases.OrderRel
  small : carrier.Countable
  dom : ∀ {x y}, before x y → x ∈ carrier ∧ y ∈ carrier
  trans : ∀ {x y z}, before x y → before y z → before x z
  total : ∀ {x y}, x ∈ carrier → y ∈ carrier → before x y ∨ x = y ∨ before y x
  acc : ∀ x ∈ carrier, Acc before x

/-- An extension preserves *all* predecessors of every old real. -/
def Extends (p q : Cond) : Prop :=
  q.carrier ⊆ p.carrier ∧ ∀ x y, y ∈ q.carrier → (p.before x y ↔ q.before x y)

instance : PartialOrder Cond where
  le := Extends
  le_refl _ := ⟨Subset.rfl, fun _ _ _ => Iff.rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1, fun x y e =>
    (h.2 x y (k.1 e)).trans (k.2 x y e)⟩
  le_antisymm p q h k := by
    refine Cond.ext (Subset.antisymm k.1 h.1) ?_
    funext x y
    exact propext ⟨fun e => (k.2 x y (p.dom e).2).mpr e,
      fun e => (h.2 x y (q.dom e).2).mpr e⟩

def empty : Cond where
  carrier := ∅
  before := fun _ _ => False
  small := countable_empty
  dom := by simp
  trans := by simp
  total := by simp
  acc := by simp

instance : OrderTop Cond where
  top := empty
  le_top _ := ⟨empty_subset _, fun _ _ h => False.elim h⟩

private theorem acc_transfer {R S : Bases.OrderRel} {A : Set Real}
    (h : ∀ x y, y ∈ A → S x y → R x y ∧ x ∈ A)
    {y} (hy : Acc R y) : y ∈ A → Acc S y := by
  induction hy with
  | intro y _ ih =>
    intro e
    exact Acc.intro y fun x hx => ih x (h x y e hx).1 (h x y e hx).2

/-- Append a previously absent real as a new last position. -/
def append (p : Cond) (a : Real) (ha : a ∉ p.carrier) : Cond where
  carrier := insert a p.carrier
  before x y := p.before x y ∨ x ∈ p.carrier ∧ y = a
  small := p.small.insert a
  dom := by
    rintro x y (h | ⟨h, rfl⟩)
    · exact ⟨Or.inr (p.dom h).1, Or.inr (p.dom h).2⟩
    · exact ⟨Or.inr h, Or.inl rfl⟩
  trans := by
    rintro x y z (h | ⟨_, rfl⟩) (k | ⟨hy, rfl⟩)
    · exact Or.inl (p.trans h k)
    · exact Or.inr ⟨(p.dom h).1, rfl⟩
    · exact (ha (p.dom k).1).elim
    · exact (ha hy).elim
  total := by
    rintro x y (rfl | hx) (rfl | hy)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨hy, rfl⟩))
    · exact Or.inl (Or.inr ⟨hx, rfl⟩)
    · exact (p.total hx hy).imp Or.inl (Or.imp_right Or.inl)
  acc := by
    let S : Bases.OrderRel := fun x y => p.before x y ∨ x ∈ p.carrier ∧ y = a
    have old (x) (hx : x ∈ p.carrier) : Acc S x := by
      refine acc_transfer (A := p.carrier) ?_ (p.acc x hx) hx
      rintro y z hz (h | ⟨_, rfl⟩)
      · exact ⟨h, (p.dom h).1⟩
      · exact (ha hz).elim
    rintro x (rfl | hx)
    · apply Acc.intro
      rintro y (h | ⟨hy, _⟩)
      · exact old y (p.dom h).1
      · exact old y hy
    · exact old x hx

theorem append_le (p : Cond) (a : Real) (ha : a ∉ p.carrier) : append p a ha ≤ p := by
  refine ⟨subset_insert _ _, fun x y hy => ⟨?_, Or.inl⟩⟩
  rintro (e | ⟨_, rfl⟩)
  · exact e
  · exact (ha hy).elim

def Dense (D : Set Cond) : Prop := ∀ p, ∃ q ∈ D, q ≤ p

def contains (a : Real) : Set Cond := {p | a ∈ p.carrier}

theorem dense_contains (a : Real) : Dense (contains a) := by
  intro p
  by_cases h : a ∈ p.carrier
  · exact ⟨p,h,le_rfl⟩
  · exact ⟨append p a h, Or.inl rfl, append_le p a h⟩

variable {G : Set Cond}

def scope (G : Set Cond) : Set Real := ⋃ p ∈ G, p.carrier

def order (G : Set Cond) : Bases.OrderRel := fun x y => ∃ p ∈ G, p.before x y

theorem mem_scope {x} : x ∈ scope G ↔ ∃ p ∈ G, x ∈ p.carrier := by
  simp [scope]

theorem order_dom {x y} (h : order G x y) : x ∈ scope G ∧ y ∈ scope G := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨mem_scope.mpr ⟨p,hp,(p.dom e).1⟩,mem_scope.mpr ⟨p,hp,(p.dom e).2⟩⟩

theorem order_iff (hg : DirectedOn (· ≥ ·) G) {p : Cond} (hp : p ∈ G)
    {x y} (hy : y ∈ p.carrier) : order G x y ↔ p.before x y := by
  refine ⟨?_,fun e => ⟨p,hp,e⟩⟩
  rintro ⟨q,hq,e⟩
  obtain ⟨r,_,hrp,hrq⟩ := hg p hp q hq
  exact (hrp.2 _ _ hy).mp ((hrq.2 _ _ (q.dom e).2).mpr e)

theorem order_trans (hg : DirectedOn (· ≥ ·) G) {x y z}
    (h : order G x y) (k : order G y z) : order G x z := by
  obtain ⟨p,hp,e⟩ := k
  exact ⟨p,hp,p.trans ((order_iff hg hp (p.dom e).1).mp h) e⟩

theorem order_total (hg : DirectedOn (· ≥ ·) G) {x y}
    (hx : x ∈ scope G) (hy : y ∈ scope G) : order G x y ∨ x = y ∨ order G y x := by
  obtain ⟨p,hp,e⟩ := mem_scope.mp hx
  obtain ⟨q,hq,f⟩ := mem_scope.mp hy
  obtain ⟨r,hr,hrp,hrq⟩ := hg p hp q hq
  exact (r.total (hrp.1 e) (hrq.1 f)).imp (fun h => ⟨r,hr,h⟩)
    (Or.imp_right fun h => ⟨r,hr,h⟩)

/-- Each point sees exactly the same past as in a condition containing it. -/
theorem order_wf (hg : DirectedOn (· ≥ ·) G) : WellFounded (order G) := by
  constructor
  intro x
  by_cases hx : x ∈ scope G
  · obtain ⟨p,hp,e⟩ := mem_scope.mp hx
    refine acc_transfer (A := p.carrier) ?_ (p.acc x e) e
    intro y z hz h
    have hy := (order_iff hg hp hz).mp h
    exact ⟨hy,(p.dom hy).1⟩
  · exact Acc.intro x fun _ h => (hx (order_dom h).2).elim

def union (hg : DirectedOn (· ≥ ·) G) (hc : G.Countable) : Cond where
  carrier := scope G
  before := order G
  small := hc.biUnion fun p _ => p.small
  dom := order_dom
  trans := order_trans hg
  total := order_total hg
  acc x _ := (order_wf hg).apply x

theorem union_le (hg : DirectedOn (· ≥ ·) G) (hc : G.Countable)
    {p : Cond} (hp : p ∈ G) : union hg hc ≤ p :=
  ⟨fun _ hx => mem_scope.mpr ⟨p,hp,hx⟩,fun _ _ hy => order_iff hg hp hy⟩

theorem closed (P : ℕ → Cond) (h : Antitone P) : ∃ r, ∀ n, r ≤ P n := by
  have hg : DirectedOn (· ≥ ·) (range P) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact ⟨P (max i j),mem_range_self _,h (le_max_left _ _),h (le_max_right _ _)⟩
  exact ⟨union hg (countable_range P),fun n => union_le hg _ (mem_range_self n)⟩

def Meets (G D : Set Cond) : Prop := ∃ p ∈ G, p ∈ D

/-- This is a hypothesis on a family of conditions, not a claim that a
generic filter meeting uncountably many requirements exists. -/
theorem short (hg : DirectedOn (· ≥ ·) G) (hm : ∀ a, Meets G (contains a)) :
    Bases.Short (order G) := by
  refine ⟨order_wf hg, fun x y => order_total hg (mem_scope.mpr (hm x))
    (mem_scope.mpr (hm y)), order_trans hg, ?_⟩
  intro a
  obtain ⟨p,hp,ha⟩ := hm a
  exact p.small.mono fun _ h => (p.dom ((order_iff hg hp ha).mp h)).1

end Idempotent_Ultrafilters.Enumeration
