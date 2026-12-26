module

public import Idempotent_Ultrafilters.AlmostOrder

/-!
# Names for subsets of countable ground sets

A name is any relation between ground elements and conditions. Membership
is witnessed by a condition belonging to the index. A decision for one
coordinate either supplies such a witness or is incompatible with all its
possible witnesses. Countable closure makes these decisions simultaneous.
No assumption about decidability or consistency is built into a name.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Forcing

open Set Filter

abbrev Name (I : Type) := I → Set Cond

def value {I : Type} (τ : Name I) (u : Ultrafilter ℕ) : Set I :=
  {i | Meets u (τ i)}

def Above (p : Cond) (D : Set Cond) : Prop := ∃ q ∈ D, p ≤ q

def Reject (p : Cond) (D : Set Cond) : Prop := ∀ q ∈ D, ¬ Compatible p q

def decision (D : Set Cond) := {p | Above p D ∨ Reject p D}

def read {I : Type} (τ : Name I) (p : Cond) : Set I := {i | Above p (τ i)}

def resolved {I : Type} (τ : Name I) := {p | ∀ i, p ∈ decision (τ i)}

variable {I K : Type} {τ : Name I} {p q : Cond} {u : Ultrafilter ℕ} {D : Set Cond}

theorem dense_decision (D : Set Cond) : Dense (decision D) := by
  intro p
  by_cases h : Reject p D
  · exact ⟨p, Or.inr h, le_rfl⟩
  unfold Reject at h
  push Not at h
  obtain ⟨q, hq, r, hp, hr⟩ := h
  exact ⟨r, Or.inl ⟨q, hq, hr⟩, hp⟩

theorem Above.strengthen (h : Above p D) (he : q ≤ p) : Above q D := by
  obtain ⟨r, hr, hs⟩ := h
  exact ⟨r, hr, he.trans hs⟩

theorem Reject.strengthen (h : Reject p D) (he : q ≤ p) : Reject q D := by
  rintro r hr ⟨s, hq, hs⟩
  exact h r hr ⟨s, hq.trans he, hs⟩

theorem decision_strengthen (h : p ∈ decision D) (he : q ≤ p) : q ∈ decision D :=
  h.imp (fun a => a.strengthen he) (fun a => a.strengthen he)

theorem dense_resolved [Countable I] (τ : Name I) : Dense (resolved τ) := by
  intro p
  obtain ⟨r, hr, he⟩ := dense_countable (fun i => decision (τ i))
    (fun _ => dense_decision _) p
  refine ⟨r, fun i => ?_, hr⟩
  obtain ⟨q, hq, he'⟩ := he i
  exact decision_strengthen hq he'

/-- At a free evaluation through a deciding condition, positive membership
is equivalent to having a positive witness already above that condition. -/
theorem truth (hf : Free u) (hp : p.val ∈ u) (h : p ∈ decision D) :
    Meets u D ↔ Above p D := by
  constructor
  · rintro ⟨q, hq, hu⟩
    exact h.resolve_right fun hn => hn q hq (compatible_mem hf hp hu)
  · rintro ⟨q, hq, he⟩
    exact ⟨q, hq, upward hf hp he⟩

theorem value_eq_read (hf : Free u) (hp : p.val ∈ u) (hr : p ∈ resolved τ) :
    value τ u = read τ p := Set.ext fun i => truth hf hp (hr i)

/-- There is a dense set of cones on each of which the *entire* name has
one fixed value, determined by the condition and name alone. -/
theorem decide_name [Countable I] (τ : Name I) (p : Cond) :
    ∃ q ≤ p, ∃ S : Set I, ∀ u : Ultrafilter ℕ, Free u → q.val ∈ u → value τ u = S := by
  obtain ⟨q, hq, he⟩ := dense_resolved τ p
  exact ⟨q, he, read τ q, fun _ hf hu => value_eq_read hf hu hq⟩

/-- Countably many names can be localized on the very same cone. -/
theorem decide_many [Countable I] [Countable K] (T : K → Name I) (p : Cond) :
    ∃ q ≤ p, ∀ k, q ∈ resolved (T k) := by
  obtain ⟨q, hq, he⟩ := dense_countable (fun k => resolved (T k))
    (fun _ => dense_resolved _) p
  refine ⟨q, hq, ?_⟩
  intro k i
  obtain ⟨r, hr, hqr⟩ := he k
  exact decision_strengthen (hr i) hqr

/-- A name for a numerical function given by its graph. If every evaluation
through p is the graph of a total function, one ground function works below
a stronger condition. -/
theorem decide_function (τ : Name (ℕ × ℕ)) (p : Cond)
    (ht : ∀ u : Ultrafilter ℕ, Free u → p.val ∈ u →
      ∃ f : ℕ → ℕ, ∀ i j, (i,j) ∈ value τ u ↔ f i = j) :
    ∃ q ≤ p, ∃ f : ℕ → ℕ, ∀ u : Ultrafilter ℕ, Free u → q.val ∈ u →
      ∀ i j, (i,j) ∈ value τ u ↔ f i = j := by
  obtain ⟨q, hq, S, he⟩ := decide_name τ p
  obtain ⟨u, hf, hm⟩ := free_below q
  obtain ⟨f, ht⟩ := ht _ hf (upward hf hm hq)
  rw [he _ hf hm] at ht
  refine ⟨q, hq, f, ?_⟩
  intro w hw h i j
  rw [he _ hw h]
  exact ht i j

/-- Countable dependent choice for persistent requirements on ground
objects: extend once per stage and preserve every step at a lower bound. -/
theorem choose_chain {α : Type} (R : Cond → α → α → Prop)
    (hm : ∀ {q p a b}, q ≤ p → R p a b → R q a b)
    (ht : ∀ p a, ∃ q ≤ p, ∃ b, R q a b) (p : Cond) (a : α) :
    ∃ q ≤ p, ∃ f : ℕ → α, f 0 = a ∧ ∀ n, R q (f n) (f (n+1)) := by
  choose Q hq F hf using ht
  let run := Nat.rec (motive := fun _ => Cond × α) (p, a)
    fun _ s => (Q s.1 s.2, F s.1 s.2)
  have ha : Antitone fun n => (run n).1 :=
    antitone_nat_of_succ_le fun n => hq (run n).1 (run n).2
  obtain ⟨r, hr⟩ := closed _ ha
  exact ⟨r, hr 0, fun n => (run n).2, rfl,
    fun n => hm (hr (n+1)) (hf (run n).1 (run n).2)⟩

/-- Membership of a condition in a free evaluation descends to the quotient. -/
theorem mem_of_quotient_eq (h : Free u) (e : quotient p = quotient q) :
    p.val ∈ u ↔ q.val ∈ u :=
  ⟨fun hp => upward h hp (quotient_le.mp e.le), fun hq => upward h hq (quotient_le.mp e.ge)⟩

/-- Translating every condition in the name to its almost-equality class
does not change its evaluation. -/
theorem quotient_value (τ : Name I) (h : Free u) :
    value τ u = {i | ∃ c ∈ quotient '' τ i, ∃ p, quotient p = c ∧ p.val ∈ u} := by
  ext i
  constructor
  · rintro ⟨p, hp, hm⟩
    exact ⟨quotient p, mem_image_of_mem _ hp, p, rfl, hm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, q, eq, hm⟩
    exact ⟨p, hp, (mem_of_quotient_eq h eq).mp hm⟩

end Idempotent_Ultrafilters.Forcing
