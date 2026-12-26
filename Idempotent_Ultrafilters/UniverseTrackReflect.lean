module

public import Idempotent_Ultrafilters.UniverseTrackDiagonal
public import Idempotent_Ultrafilters.UniverseTrackStep

/-! # Reflection of closed tests on sequences of ground labels -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Track

open ForcingName Set

variable {M N : Set V}

variable {w : Mixed.Family} {D X : Set ℕ} {U : V} {Q : Rule}

theorem extract (h : TransitiveZF M) (l : Local Q) {g : ℕ → V}
    (hg : omegaGraph g ∈ M)
    (matchX : ∀ n i, i < length (g n) → (i ∈ X ↔ i ∈ bits (g n)))
    (step : ∀ n, Step U Q (g n) (g (n+1))) :
    ∃ s, omegaGraph s ∈ M ∧ (∀ i, s i ∈ U) ∧ ∀ n, Q n X s := by
  let s (i : ℕ) := data (g (i+1)) i
  have hi (n) : n ≤ length (g n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => rw [(step n).1]; exact Nat.succ_le_succ ih
  have eq (i n) (e : i < n) : s i = data (g n) i := by
    induction n, e using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans ((step n).2 i (lt_of_lt_of_le hn (hi n))).2.1
  refine ⟨s,omegaGraph_of_term h ?_,fun i => ((step (i+1)).2 i (hi (i+1))).1,?_⟩
  · have i := (first M 0).num h
    have a := Diagonal.term h hg (Number.succ i h)
    exact ((a.rightPart h).rightPart h).readAt i h
  · intro n
    have e := ((step (n+1)).2 n (hi (n+1))).2.2
    exact (l n X _ s _ (fun i u => matchX _ i (lt_trans u (hi (n+1))))
      (fun i u => eq i _ (Nat.lt_succ_of_lt u))).mpr e

/-- The source track need not have a code in the smaller universe.
A reflected track does have one. -/
theorem reflect (r : BranchReflection M w D) (h : TransitiveZF M) (hu : U ∈ M)
    (d : Internal M Q) (l : Local Q)
    (sx : X ⊆ D) (xi : X.Infinite)
    {s : ℕ → V} (hs : ∀ i, s i ∈ U) (p : ∀ n, Q n X s) :
    ∃ Y ∈ w, ∃ t, omegaGraph t ∈ M ∧ (∀ i, t i ∈ U) ∧ ∀ n, Q n Y t := by
  obtain ⟨C,mc,ec⟩ := vertex_bound h hu
  have path (n) : vertex X s n ∈ C ∧
      (∀ i, i < length (vertex X s n) → (i ∈ X ↔ i ∈ bits (vertex X s n))) ∧
      Step U Q (vertex X s n) (vertex X s (n+1)) := by
    refine ⟨ec X s hs n,?_,vertex_step l hs p n⟩
    rw [vertex_length,vertex_bits]
    intro i hi
    exact (and_iff_left (show i ∈ Iio n from hi)).symm
  obtain ⟨Y,hy,g,hg,steps⟩ := r.of_relation h mc (R := Step U Q)
    (C := fun v i => i < length v) (B := fun v i => i ∈ bits v) (step_def h hu d)
    (fun a i => (i.mem ((a.leftPart h).num h)).congr fun _ _ => nat_mem)
    (fun a i => FilterTest.digit i (((a.rightPart h).leftPart h).toReal h)) sx xi path
  exact ⟨Y,hy,extract h l hg (fun n => (steps n).2.1) (fun n => (steps n).2.2)⟩

end Idempotent_Ultrafilters.Universe.Track
