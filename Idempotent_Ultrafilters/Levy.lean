module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Hom.Basic

/-!
# The finite-condition Lévy collapse

The coordinates are pairs (ξ,n). Values at a coordinate belong to the
strict initial segment below ξ. Nothing is ever assigned at a coordinate
whose allowed set of values is empty. We use the forcing convention:
smaller conditions have larger graphs.
-/

@[expose] public section

open Set

namespace Idempotent_Ultrafilters.Levy

@[ext] structure Cond (κ : Type*) [LinearOrder κ] where
  graph : Set (κ × ℕ × κ)
  finite : graph.Finite
  bound : ∀ {ξ n η}, (ξ,n,η) ∈ graph → η < ξ
  single : ∀ {ξ n η θ}, (ξ,n,η) ∈ graph → (ξ,n,θ) ∈ graph → η = θ

variable {κ : Type*} [LinearOrder κ] {p q r : Cond κ} {ξ η θ : κ} {n : ℕ}

instance : PartialOrder (Cond κ) where
  le p q := q.graph ⊆ p.graph
  le_refl _ := Subset.rfl
  le_trans _ _ _ h k := k.trans h
  le_antisymm _ _ h k := Cond.ext (Subset.antisymm k h)

theorem le_iff : p ≤ q ↔ q.graph ⊆ p.graph := Iff.rfl

instance : OrderTop (Cond κ) where
  top := ⟨∅,finite_empty,fun h => False.elim h,fun h => False.elim h⟩
  le_top _ := empty_subset _

def Compatible (p q : Cond κ) : Prop := ∃ r, r ≤ p ∧ r ≤ q

def Agrees (p q : Cond κ) : Prop :=
  ∀ ⦃ξ n η θ⦄, (ξ,n,η) ∈ p.graph → (ξ,n,θ) ∈ q.graph → η = θ

theorem Compatible.agrees (h : Compatible p q) : Agrees p q := by
  obtain ⟨r,hp,hq⟩ := h
  exact fun _ _ _ _ a b => r.single (hp a) (hq b)

def join (h : Agrees p q) : Cond κ where
  graph := p.graph ∪ q.graph
  finite := p.finite.union q.finite
  bound := fun e => e.elim p.bound q.bound
  single := by
    rintro ξ n η θ (a | a) (b | b)
    · exact p.single a b
    · exact h a b
    · exact (h b a).symm
    · exact q.single a b

theorem join_left (h : Agrees p q) : join h ≤ p := subset_union_left
theorem join_right (h : Agrees p q) : join h ≤ q := subset_union_right

theorem compatible_iff : Compatible p q ↔ Agrees p q :=
  ⟨Compatible.agrees,fun h => ⟨join h,join_left h,join_right h⟩⟩

def Vacant (p : Cond κ) (ξ : κ) (n : ℕ) : Prop := ∀ η, (ξ,n,η) ∉ p.graph

def put (h : Vacant p ξ n) (e : η < ξ) : Cond κ where
  graph := insert (ξ,n,η) p.graph
  finite := p.finite.insert _
  bound := by
    rintro a m b (k | k)
    · cases k
      exact e
    · exact p.bound k
  single := by
    rintro a m b c (i | i) (j | j)
    · cases i
      cases j
      rfl
    · cases i
      exact (h _ j).elim
    · cases j
      exact (h _ i).elim
    · exact p.single i j

theorem put_le (h : Vacant p ξ n) (e : η < ξ) : put h e ≤ p := subset_insert _ _

theorem put_mem (h : Vacant p ξ n) (e : η < ξ) : (ξ,n,η) ∈ (put h e).graph := Or.inl rfl

theorem finite_bound (p : Cond κ) :
    ∃ N : ℕ, ∀ ⦃ξ n η⦄, (ξ,n,η) ∈ p.graph → n < N := by
  obtain ⟨m,hm⟩ := (p.finite.image (fun t => t.2.1)).bddAbove
  exact ⟨m+1,fun _ _ _ h => Nat.lt_succ_of_le (hm (mem_image_of_mem _ h))⟩

theorem fresh (p : Cond κ) (b : ℕ) : ∃ n ≥ b, ∀ ξ, Vacant p ξ n := by
  obtain ⟨N,hN⟩ := finite_bound p
  exact ⟨max b N,le_max_left _ _,fun _ _ e => (hN e).not_ge (le_max_right _ _)⟩

def Dense (D : Set (Cond κ)) : Prop := ∀ p, ∃ q ∈ D, q ≤ p

def Meets (G D : Set (Cond κ)) : Prop := ∃ p ∈ G, p ∈ D

/-- Keep precisely the levels strictly below β. -/
def lower (β : κ) (p : Cond κ) : Cond κ where
  graph := {t ∈ p.graph | t.1 < β}
  finite := p.finite.subset fun _ e => e.1
  bound := fun e => p.bound e.1
  single := fun e f => p.single e.1 f.1

@[simp] theorem mem_lower {β : κ} : (ξ,n,η) ∈ (lower β p).graph ↔
    (ξ,n,η) ∈ p.graph ∧ ξ < β := Iff.rfl

theorem le_lower (p : Cond κ) (β : κ) : p ≤ lower β p := fun _ e => e.1

theorem lower_mono (β : κ) : Monotone (lower β) :=
  fun _ _ h _ e => ⟨h e.1,e.2⟩

theorem lower_lower {α β : κ} (h : α ≤ β) (p : Cond κ) :
    lower α (lower β p) = lower α p := by
  apply Cond.ext
  ext ⟨ξ,n,η⟩
  simp only [mem_lower]
  exact ⟨fun e => ⟨e.1.1,e.2⟩, fun e => ⟨⟨e.1,e.2.trans_le h⟩,e.2⟩⟩

def Below (β : κ) (p : Cond κ) : Prop := ∀ ⦃ξ n η⦄, (ξ,n,η) ∈ p.graph → ξ < β

theorem below_lower (β : κ) (p : Cond κ) : Below β (lower β p) := fun _ _ _ e => e.2

theorem Below.eq_lower {β : κ} (h : Below β p) : lower β p = p :=
  le_antisymm (fun ⟨_,_,_⟩ e => ⟨e,h e⟩) (le_lower p β)

theorem bounded [NoMaxOrder κ] [Nonempty κ] (p : Cond κ) : ∃ β, Below β p := by
  obtain ⟨α,hα⟩ := (p.finite.image Prod.fst).bddAbove
  obtain ⟨β,hβ⟩ := exists_gt α
  exact ⟨β,fun _ _ _ e => lt_of_le_of_lt (hα (mem_image_of_mem _ e)) hβ⟩

/-- Any strengthening of the initial part lifts to a strengthening of the
whole condition without further changing that initial part. -/
theorem lift_lower {β : κ} (hq : Below β q) (h : q ≤ lower β p) :
    ∃ r ≤ p, lower β r = q := by
  have e : Agrees p q := by
    intro ξ n η θ a b
    exact q.single (h ⟨a,hq b⟩) b
  refine ⟨join e,join_left e,le_antisymm ?_ ?_⟩
  · exact fun ⟨_,_,_⟩ a => ⟨Or.inr a,hq a⟩
  · rintro ⟨ξ,n,η⟩ ⟨a|a,b⟩
    · exact h ⟨a,b⟩
    · exact a

def DenseBelow (β : κ) (D : Set (Cond κ)) : Prop :=
  ∀ p, Below β p → ∃ q ∈ D, Below β q ∧ q ≤ p

theorem dense_lower {β : κ} {D : Set (Cond κ)} (hd : DenseBelow β D) :
    Dense (lower β ⁻¹' D) := by
  intro p
  obtain ⟨q,hq,hb,he⟩ := hd (lower β p) (below_lower _ _)
  obtain ⟨r,hr,eq⟩ := lift_lower hb he
  exact ⟨r,show lower β r ∈ D by rwa [eq],hr⟩

theorem meets_lower {β : κ} {D G : Set (Cond κ)} :
    Meets (lower β '' G) D ↔ Meets G (lower β ⁻¹' D) := by
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,e⟩
    exact ⟨p,hp,e⟩
  · rintro ⟨p,hp,e⟩
    exact ⟨lower β p,mem_image_of_mem _ hp,e⟩

/-- The initial segments are complete suborders: a condition in an
initial segment is compatible with p precisely when it is compatible
with the corresponding projection of p. -/
theorem compatible_lower {β : κ} (hq : Below β q) :
    Compatible p q ↔ Compatible (lower β p) q := by
  rw [compatible_iff,compatible_iff]
  exact ⟨fun h _ _ _ _ a b => h a.1 b,fun h _ _ _ _ a b => h ⟨a,hq b⟩ b⟩

end Idempotent_Ultrafilters.Levy
