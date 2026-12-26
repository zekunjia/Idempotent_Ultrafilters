module

public import Idempotent_Ultrafilters.MassBoundBook
public import Idempotent_Ultrafilters.UniverseSearchRule
public import Idempotent_Ultrafilters.UniverseTrackLift

/-! # Finite searches sharing one shift across an increasing list of windows -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set

open Demand Track

variable {P g U b : V} {X Y : Set ℕ} {s t : ℕ → V} {u v : ℕ → ℕ} {k n l : ℕ}

def Covers (s : ℕ → V) (g a : V) (k : ℕ) :=
  ∀ j < k, ZFSet.pair ∅ (leftPart (s j)) ∈ tests a ∧
    ZFSet.pair g (leftPart (s j)) ∈ tests a

def Fits (X : Set ℕ) (s : ℕ → V) (g b : V) (k n : ℕ) :=
  start (leftPart b) = k ∧ num (rightPart b) = n ∧ Covers s g (leftPart b) k ∧
    ∀ m ≤ n, nat m ∈ base (leftPart b) ↔ m ∈ X

def Request (U P : V) (l : ℕ) (X : Set ℕ) (s : ℕ → V) (u : ℕ → ℕ) :=
  ∃ g ∈ U, (∀ i < l, nat i ∈ g ↔ rightPart (s i) = nat 1) ∧
    ∀ k < l, ∃ b ∈ P, Fits X s g b k (u k)

def check (U P : V) : Query :=
  fun n X s u => ∀ l < n, (∀ k < l, u k < n) → Request U P l X s u

theorem transfer_request (hl : l ≤ n) (hu : ∀ k < l, u k < n)
    (ex : ∀ i < n, i ∈ X ↔ i ∈ Y) (es : ∀ i < n, s i = t i) (eu : ∀ i < n, u i = v i)
    (h : Request U P l X s u) : Request U P l Y t v := by
  obtain ⟨g,hg,a,z⟩ := h
  refine ⟨g,hg,fun i hi => ?_,fun k hk => ?_⟩
  · rw [← es i (lt_of_lt_of_le hi hl)]
    exact a i hi
  rw [← eu k (lt_of_lt_of_le hk hl)]
  obtain ⟨b,hb,kb,nb,c,d⟩ := z k hk
  refine ⟨b,hb,kb,nb,fun j hj => ?_,fun m hm =>
    (d m hm).trans (ex m (lt_of_le_of_lt hm (hu k hk)))⟩
  rw [← es j (lt_of_lt_of_le (lt_trans hj hk) hl)]
  exact c j hj

theorem check_move (ex : ∀ i < n, i ∈ X ↔ i ∈ Y) (es : ∀ i < n, s i = t i)
    (eu : ∀ i < n, u i = v i) (h : check U P n X s u) : check U P n Y t v := by
  intro l hl b
  have a (k) (hk : k < l) : u k < n := (eu k (lt_trans hk hl)).symm ▸ b k hk
  exact transfer_request hl.le a ex es eu (h l hl a)

theorem finite_test (U P : V) : Query.FiniteTest (check U P) where
  parameters _ _ _ _ _ _ ex es :=
    ⟨check_move ex es (fun _ _ => rfl),
      check_move (fun i hi => (ex i hi).symm) (fun i hi => (es i hi).symm) (fun _ _ => rfl)⟩
  choices _ _ _ _ _ eu :=
    ⟨check_move (fun _ _ => Iff.rfl) (fun _ _ => rfl) eu,
      check_move (fun _ _ => Iff.rfl) (fun _ _ => rfl) (fun i hi => (eu i hi).symm)⟩
  down _ _ _ _ _ le h i hi b :=
    h i (lt_of_lt_of_le hi le) fun k hk => lt_of_lt_of_le (b k hk) le

theorem all_checks : (∀ n, check U P n X s u) ↔ ∀ l, Request U P l X s u := by
  refine ⟨fun h l => ?_,fun h _ l _ _ => h l⟩
  apply h (l + (Finset.range l).sup u + 1) l (by omega)
  intro k hk
  have a : u k ≤ (Finset.range l).sup u :=
    Finset.le_sup (f := u) (Finset.mem_range.mpr hk)
  omega

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
