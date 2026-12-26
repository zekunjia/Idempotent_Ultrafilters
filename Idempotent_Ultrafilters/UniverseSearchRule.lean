module

public import Idempotent_Ultrafilters.UniverseSearchTree
public import Idempotent_Ultrafilters.CollapseTrack

/-! # Local numerical searches over variable labels -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Track

open ForcingName Set

variable {M N : Set V}

abbrev Query := ℕ → Set ℕ → (ℕ → V) → (ℕ → ℕ) → Prop

namespace Query

variable {C : Query}

structure FiniteTest (C : Query) : Prop where
  parameters : ∀ u, Local fun n X s => C n X s u
  choices : ∀ X s n u v, (∀ i < n, u i = v i) → (C n X s u ↔ C n X s v)
  down : ∀ X s n m u, n ≤ m → C m X s u → C n X s u

def Coded (M : Set V) (C : Query) : Prop :=
  ∀ {k} {i : Env k → ℕ} {X : Env k → Set ℕ} {r : Env k → V},
    Number M i → RealTerm M X → Term M r →
      Definable M fun v => C (size (i v)) (X v) (readAt (r v)) (entry (i v))

def test (C : Query) (i j : ℕ) : Rule :=
  fun n X s => extendsByOne i j ∧ n = size i ∧ C n X s (entry i)

theorem test_local (l : FiniteTest C) (i j : ℕ) : Local (test C i j) :=
  fun n X Y s t ex es =>
    and_congr_right fun _ => and_congr_right fun _ => l.parameters (entry i) n X Y s t ex es

theorem test_internal (h : TransitiveZF M) (p : Coded M C) : EdgeInternal M (test C) := by
  intro k i j n X r hi hj hn hx hr
  apply (extendsByOne_def h hi hj).and
  apply (((hn.eq (size_def h hi)).congr fun _ _ => nat_inj.eq_iff).and
    (p hi hx hr)).congr
  intro v _
  exact and_congr_right fun e => by rw [e]

theorem edges_eq (C : Query) (X : Set ℕ) (s : ℕ → V) :
    Edges (test C) X s =
      fun i j => extendsByOne i j ∧ C (size i) X s (entry i) := by
  funext i j
  apply propext
  constructor
  · rintro ⟨_,e,rfl,d⟩
    exact ⟨e,d⟩
  · exact fun e => ⟨_,e.1,rfl,e.2⟩

theorem search (l : FiniteTest C) (X : Set ℕ) (s : ℕ → V) :
    ¬ WellFounded (Edges (test C) X s) ↔ ∃ u, ∀ n, C n X s u := by
  rw [edges_eq]
  exact search_iff (Q := fun n u => C n X s u) (l.choices X s) (l.down X s)

end Query

end Idempotent_Ultrafilters.Universe.Track
