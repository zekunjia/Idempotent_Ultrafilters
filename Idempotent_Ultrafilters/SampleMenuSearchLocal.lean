module

public import Idempotent_Ultrafilters.SampleMenuSearch

/-! # Prefix dependence of the paired-choice test -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.MenuTable

open Menu

private theorem check_move {T : MenuTable} {A : V} {n : ℕ}
    {X Y : Set ℕ} {s t : ℕ → V} {u v : ℕ → ℕ}
    (ex : ∀ i < n, i ∈ X ↔ i ∈ Y) (es : ∀ i < n, s i = t i)
    (eu : ∀ i < n, u i = v i) (p : T.Check A n X s u) : T.Check A n Y t v := by
  have sl (k i : ℕ) (hi : i < n) : slot u k i = slot v k i := by
    unfold slot
    rw [eu i hi]
  have ke (k i : ℕ) (hi : i < n) : key s u k i = key t v k i := by
    unfold key
    rw [sl k i hi,es i hi]
  intro i hi
  obtain ⟨co,bit,le,mem,row⟩ := p i hi
  rw [← sl 2 i hi,← es i hi,← ke 0 i hi,← ke 1 i hi]
  refine ⟨?_,bit,le,fun ht => (ex _ ht).mp (mem ht),?_⟩
  · intro j hj
    rw [← ke 0 j hj,← ke 1 j hj]
    exact co j hj
  · intro j hj e
    rw [← ke 0 _ e,← ke 1 _ e]
    exact row j hj e

theorem finite_test (T : MenuTable) (A : V) : Track.Query.FiniteTest (T.Check A) where
  parameters _ _ _ _ _ _ ex es :=
    ⟨check_move ex es (fun _ _ => rfl),
      check_move (fun i hi => (ex i hi).symm) (fun i hi => (es i hi).symm) (fun _ _ => rfl)⟩
  choices _ _ _ _ _ eu :=
    ⟨check_move (fun _ _ => Iff.rfl) (fun _ _ => rfl) eu,
      check_move (fun _ _ => Iff.rfl) (fun _ _ => rfl) (fun i hi => (eu i hi).symm)⟩
  down _ _ _ _ _ := check_down

end Idempotent_Ultrafilters.Universe.Sample.MenuTable
