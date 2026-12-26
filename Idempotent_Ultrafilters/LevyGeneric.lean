module

public import Idempotent_Ultrafilters.Levy
public import Mathlib.Data.Set.Countable

/-!
# The generic maps of the collapse

Two families of dense sets guarantee total maps and arbitrarily late
occurrences of every allowed value. The existence of a directed family
meeting the indicated dense sets is kept as a hypothesis.
-/

@[expose] public section

open Set

namespace Idempotent_Ultrafilters.Levy

variable {κ : Type*} [LinearOrder κ] {ξ η θ β : κ} {n : ℕ} {G : Set (Cond κ)}

def specified (ξ : κ) (n : ℕ) : Set (Cond κ) := {p | ∃ η, (ξ,n,η) ∈ p.graph}

def hit (ξ η : κ) (b : ℕ) : Set (Cond κ) := {p | ∃ n ≥ b, (ξ,n,η) ∈ p.graph}

theorem dense_specified (h : (Iio ξ).Nonempty) (n : ℕ) : Dense (specified ξ n) := by
  intro p
  by_cases e : Vacant p ξ n
  · obtain ⟨η,hη⟩ := h
    exact ⟨put e hη,⟨η,put_mem e hη⟩,put_le e hη⟩
  · unfold Vacant at e
    push Not at e
    exact ⟨p,e,le_rfl⟩

theorem dense_hit (h : η < ξ) (b : ℕ) : Dense (hit ξ η b) := by
  intro p
  obtain ⟨m,hm,he⟩ := fresh p b
  exact ⟨put (he ξ) h,⟨m,hm,put_mem (he ξ) h⟩,put_le _ _⟩

theorem denseBelow_specified (h : (Iio ξ).Nonempty) (hβ : ξ < β) (n : ℕ) :
    DenseBelow β (specified ξ n) := by
  intro p hp
  obtain ⟨q,⟨η,hη⟩,he⟩ := dense_specified h n p
  exact ⟨lower β q,⟨η,hη,hβ⟩,below_lower _ _,(lower_mono β he).trans_eq hp.eq_lower⟩

theorem denseBelow_hit (h : η < ξ) (hβ : ξ < β) (b : ℕ) :
    DenseBelow β (hit ξ η b) := by
  intro p hp
  obtain ⟨q,⟨m,hm,e⟩,he⟩ := dense_hit h b p
  exact ⟨lower β q,⟨m,hm,e,hβ⟩,below_lower _ _,(lower_mono β he).trans_eq hp.eq_lower⟩

/-- The union of the graphs at a single level. -/
def entry (G : Set (Cond κ)) (ξ : κ) (n : ℕ) (η : κ) : Prop :=
  ∃ p ∈ G, (ξ,n,η) ∈ p.graph

theorem entry_bound (h : entry G ξ n η) : η < ξ := by
  obtain ⟨p,_,e⟩ := h
  exact p.bound e

theorem entry_single (hd : DirectedOn (· ≥ ·) G)
    (h : entry G ξ n η) (k : entry G ξ n θ) : η = θ := by
  obtain ⟨p,hp,a⟩ := h
  obtain ⟨q,hq,b⟩ := k
  obtain ⟨r,_,e,f⟩ := hd p hp q hq
  exact r.single (e a) (f b)

theorem entry_lower (h : ξ < β) :
    entry (lower β '' G) ξ n η ↔ entry G ξ n η := by
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,e⟩
    exact ⟨p,hp,e.1⟩
  · rintro ⟨p,hp,e⟩
    exact ⟨lower β p,mem_image_of_mem _ hp,e,h⟩

structure GenericAt (G : Set (Cond κ)) (ξ : κ) : Prop where
  directed : DirectedOn (· ≥ ·) G
  total : (Iio ξ).Nonempty → ∀ n, Meets G (specified ξ n)
  onto : ∀ η, η < ξ → ∀ b, Meets G (hit ξ η b)

theorem GenericAt.lower (hg : GenericAt G ξ) (h : ξ < β) :
    GenericAt (Levy.lower β '' G) ξ := by
  constructor
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    obtain ⟨r,hr,a,b⟩ := hg.directed p hp q hq
    exact ⟨_,mem_image_of_mem _ hr,lower_mono β a,lower_mono β b⟩
  · intro he m
    obtain ⟨p,hp,a,ha⟩ := hg.total he m
    exact ⟨_,mem_image_of_mem _ hp,a,ha,h⟩
  · intro a ha b
    obtain ⟨p,hp,m,hm,e⟩ := hg.onto a ha b
    exact ⟨_,mem_image_of_mem _ hp,m,hm,e,h⟩

theorem GenericAt.graph (hg : GenericAt G ξ) (h : (Iio ξ).Nonempty) :
    ∃ f : ℕ → Iio ξ, (∀ n η, entry G ξ n η ↔ (f n).val = η) ∧
      ∀ y, ∀ b, ∃ n ≥ b, f n = y := by
  have ex (m : ℕ) : ∃ η, entry G ξ m η := by
    obtain ⟨p,hp,a,ha⟩ := hg.total h m
    exact ⟨a,p,hp,ha⟩
  choose g he using ex
  let f : ℕ → Iio ξ := fun m => ⟨g m,entry_bound (he m)⟩
  refine ⟨f,fun m a => ⟨fun e => entry_single hg.directed (he m) e,?_⟩,?_⟩
  · rintro rfl
    exact he m
  · intro y b
    obtain ⟨p,hp,m,hm,e⟩ := hg.onto y.val y.property b
    exact ⟨m,hm,Subtype.ext (entry_single hg.directed (he m) ⟨p,hp,e⟩)⟩

theorem GenericAt.surjection (hg : GenericAt G ξ) (h : (Iio ξ).Nonempty) :
    ∃ f : ℕ → Iio ξ, Function.Surjective f ∧ ∀ n, entry G ξ n (f n).val := by
  obtain ⟨f,he,hf⟩ := hg.graph h
  refine ⟨f,fun y => ?_,fun m => (he m _).mpr rfl⟩
  obtain ⟨m,_,hm⟩ := hf y 0
  exact ⟨m,hm⟩

theorem GenericAt.countable (hg : GenericAt G ξ) : (Iio ξ).Countable := by
  rcases (Iio ξ).eq_empty_or_nonempty with e | h
  · rw [e]
    exact countable_empty
  · obtain ⟨_,hs,_⟩ := hg.surjection h
    exact hs.countable.to_set

end Idempotent_Ultrafilters.Levy
