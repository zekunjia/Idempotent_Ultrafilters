module

public import Idempotent_Ultrafilters.UniverseTrack
public import Idempotent_Ultrafilters.UniverseProjectPair
public import Idempotent_Ultrafilters.UniverseTwoStep

/-! # A graph of finite tests over arbitrary ground alphabets -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Track

open ForcingName Set

variable {M N : Set V}

noncomputable def length (u : V) := num (leftPart u)
noncomputable def bits (u : V) := asReal (leftPart (rightPart u))
noncomputable def data (u : V) := readAt (rightPart (rightPart u))

def Step (U : V) (Q : Rule) (u v : V) : Prop :=
  length v = length u + 1 ∧
    ∀ i < length u, data u i ∈ U ∧ data u i = data v i ∧ Q i (bits u) (data u)

variable {U : V} {Q : Rule}

theorem step_def (h : TransitiveZF M) (hu : U ∈ M) (d : Internal M Q) :
    Definable M fun v : Env 2 => Step U Q (v 0) (v 1) := by
  have a := first M 1
  have b := (first M 0).weaken
  have n := (a.leftPart h).num h
  have m := (b.leftPart h).num h
  have x := ((a.rightPart h).leftPart h).toReal h
  have s := (a.rightPart h).rightPart h
  have t := (b.rightPart h).rightPart h
  apply ((m.eq (Number.succ n h)).congr fun _ _ => nat_inj.eq_iff).and
  apply allNat h
  have i := (first M 2).num h
  have u := s.weaken.readAt i h
  apply ((i.mem n.lift).congr fun _ _ => nat_mem).imp
  exact (u.mem (Term.param hu)).and
    ((u.eq (t.weaken.readAt i h)).and (d i x.weaken s.weaken))

noncomputable def vertex (X : Set ℕ) (s : ℕ → V) (n : ℕ) :=
  ZFSet.pair (nat n) (ZFSet.pair (real (X ∩ Iio n)) (initial s n))

@[simp] theorem vertex_length (X : Set ℕ) (s : ℕ → V) (n : ℕ) :
    length (vertex X s n) = n := by simp [length,vertex]

@[simp] theorem vertex_bits (X : Set ℕ) (s : ℕ → V) (n : ℕ) :
    bits (vertex X s n) = X ∩ Iio n := by simp [bits,vertex]

theorem vertex_data (X : Set ℕ) (s : ℕ → V) {i n : ℕ} (hi : i < n) :
    data (vertex X s n) i = s i := by simp [data,vertex,initial_read s hi]

theorem vertex_bound (h : TransitiveZF M) (hu : U ∈ M) :
    ∃ C ∈ M, ∀ X s, (∀ i, s i ∈ U) → ∀ n, vertex X s n ∈ C := by
  obtain ⟨T,mt,et⟩ := initial_bound h hu
  obtain ⟨Z,mz,ez⟩ := Fusion.bound h (reals_mem h) mt
  obtain ⟨C,mc,ec⟩ := Fusion.bound h h.infinity mz
  refine ⟨C,mc,?_⟩
  intro X s hs n
  exact ec _ (nat_mem_omega n) _ (ez _ (mem_family.mpr
    (Two.finite_real h ((finite_Iio n).subset inter_subset_right))) _ (et s hs n))

theorem vertex_step (l : Local Q) {X : Set ℕ} {s : ℕ → V} (hs : ∀ i, s i ∈ U)
    (p : ∀ n, Q n X s) (n : ℕ) : Step U Q (vertex X s n) (vertex X s (n+1)) := by
  rw [Step,vertex_length,vertex_length,vertex_bits]
  refine ⟨rfl,?_⟩
  intro i hi
  refine ⟨by rw [vertex_data X s hi]; exact hs i,?_,?_⟩
  · rw [vertex_data X s hi,vertex_data X s (Nat.lt_succ_of_lt hi)]
  · exact (l i _ X _ s (fun j hj => and_iff_left (show j ∈ Iio n from lt_trans hj hi))
      (fun _ hj => vertex_data X s (lt_trans hj hi))).mpr (p i)

end Idempotent_Ultrafilters.Universe.Track
