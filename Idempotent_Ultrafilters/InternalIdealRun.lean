module

public import Idempotent_Ultrafilters.InternalIdealPath

/-! # Reading a triangular array from a path -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Arrays

open Set Binary Words ForcingName
open scoped Classical

variable {M : Set V} {T : ℕ → Set ℕ} {s : ℕ → Stage}

noncomputable def grid (s : ℕ → Stage) (i j : ℕ) :=
  Words.decode ((s j).r + (s i).l)

namespace Run

variable (a : Run M T s)
include a

theorem test (i) : (s i).F ⊆ T i := by
  have e (n) : (s n).i = n := by
    induction n with
    | zero => exact a.init.1
    | succ n ih => rw [(a.step n).2.1,ih]
  cases i with
  | zero => exact a.init.2.subset
  | succ i =>
    rw [(a.step i).2.2,Stage.update,e]
    exact inter_subset_right

theorem falling : Antitone (fun i => (s i).F) := by
  apply antitone_nat_of_succ_le
  intro i
  change (s (i+1)).F ⊆ (s i).F
  rw [(a.step i).2.2]
  exact fun _ e => e.1.1.1

theorem later {i j : ℕ} (ij : i < j) {n} (e : n ∈ (s j).F) :
    n ∈ blockSection (s i).F (s i).l ∧ n ∈ blockSection (s i).F (s i).r := by
  have t : n ∈ (s (i+1)).F := a.falling ij e
  rw [(a.step i).2.2] at t
  exact ⟨t.1.1.2,t.1.2⟩

theorem increasing : StrictMono (fun i => low (s i).l) := by
  intro i j ij
  exact (low_le_high (a.step i).1.1).trans_lt
    (a.later ij (a.step j).1.2.2.2.1).1.1

theorem sum (i j) : encode (grid s i j) = (s j).r + (s i).l := by
  apply Words.encode_decode
  have := (a.step i).1.1
  omega

theorem ends {i j} (ij : i < j) :
    lo (grid s i j) = low (s i).l ∧ hi (grid s i j) = low (s j).l := by
  rw [← low_encode,← high_encode,a.sum]
  have e := a.later ij (a.step j).1.2.2.2.2
  have pair := split_add (a.step i).1.1 (a.step j).1.2.1
    ((pow_dvd_iff (a.step j).1.2.1).mpr e.1.1)
  exact ⟨pair.1,pair.2.trans (a.step j).1.2.2.1.symm⟩

theorem packet {i j : ℕ} {ls : List (ℕ × ℕ)}
    (ok : (i :: j :: indices ls).Pairwise (· < ·)) :
    encode (assemble (grid s) i j ls) ∈ (s i).F := by
  induction ls generalizing i j with
  | nil =>
    have ij : i < j := (List.pairwise_cons.mp ok).1 j (by simp)
    rw [assemble,a.sum]
    exact (a.later ij (a.step j).1.2.2.2.2).1.2
  | cons x ls ih =>
    obtain ⟨k,m⟩ := x
    obtain ⟨hh,hp⟩ := List.pairwise_cons.mp ok
    have ij := hh j (by simp)
    obtain ⟨hj,hq⟩ := List.pairwise_cons.mp hp
    have jk := hj k (by simp [indices])
    have e := (a.later jk (ih hq)).2
    have g := (a.later ij e.2).1
    have sep : hi (grid s i j) < lo (assemble (grid s) k m ls) := by
      rw [(a.ends ij).2,← low_encode,(a.step j).1.2.2.1]
      exact e.1
    rw [assemble,encode_glue sep,a.sum,Nat.add_comm ((s j).r + (s i).l),← Nat.add_assoc]
    exact g.2

variable {J : Mixed.Family} {C : Set ℕ} {f : ℕ → Set ℕ} {I : Words.Instance}

omit a in
theorem build (m : Menu M J C I f) (d : Run M (tasks J C f) s) :
    ∃ S : Solution I, S.y = (fun i => low (s i).l) ∧ S.w = grid s ∧
      (∀ i, S.bit i = true ↔ Accept J C (f i)) ∧ range S.y ⊆ C := by
  have inside (i) : low (s i).l ∈ C := by
    rw [(d.step i).1.2.2.1]
    exact (d.test i (d.step i).1.2.2.2.2).2
  let u : Solution I := {
    y := fun i => low (s i).l
    inc := d.increasing
    inside := fun i => m.sub (inside i)
    w := grid s
    ends := fun _ _ ij => d.ends ij
    bit := fun i => Decidable.decide (Accept J C (f i))
    tests := by
      intro i j ls ok k ki
      rw [← m.rows,← sign_mask,decide_eq_true_eq]
      exact (d.test k (d.falling ki (d.packet ok))).1 }
  exact ⟨u,rfl,rfl,fun _ => decide_eq_true_iff,range_subset_iff.mpr inside⟩

end Run

end Idempotent_Ultrafilters.Universe.Arrays
