module

public import Idempotent_Ultrafilters.RawAlignment
public import Idempotent_Ultrafilters.UniverseEncoding
public import Idempotent_Ultrafilters.UniverseBinary
public import Idempotent_Ultrafilters.UniverseDiagonal

/-! # Internal coding of four binary tracks and one numerical track -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName Set

variable {M : Set V}

def bits (z : ℕ → ℕ) (t : ℕ) : Set ℕ := {i | z (Bases.cell t i) = 1}

def cutoff (z : ℕ → ℕ) (i : ℕ) := z (Bases.cell 4 i)

def TrackBit (t : ℕ) (X : Set ℕ) (i b : ℕ) : Prop :=
  ∀ j, i = Bases.cell t j → (b = 1 ↔ j ∈ X)

def TrackValue (A B R S : Set ℕ) (k : ℕ → ℕ) (i b : ℕ) : Prop :=
  TrackBit 0 A i b ∧ TrackBit 1 B i b ∧ TrackBit 2 R i b ∧ TrackBit 3 S i b ∧
    ∀ j, i = Bases.cell 4 j → b = k j

theorem track_total (A B R S : Set ℕ) (k : ℕ → ℕ) (i : ℕ) :
    ∃ b, TrackValue A B R S k i b := by
  classical
  by_cases hi : ∃ t j, i = Bases.cell t j
  · obtain ⟨t,j,rfl⟩ := hi
    let f (t j : ℕ) := if t = 4 then k j else
      if (t = 0 ∧ j ∈ A) ∨ (t = 1 ∧ j ∈ B) ∨ (t = 2 ∧ j ∈ R) ∨ (t = 3 ∧ j ∈ S)
      then 1 else 0
    refine ⟨f t j,?_,?_,?_,?_,?_⟩ <;> intro n e <;>
      obtain ⟨rfl,rfl⟩ := Bases.cell_injective e <;> simp [f]
  · refine ⟨0,?_,?_,?_,?_,?_⟩ <;> intro n e <;> exact (hi ⟨_,n,e⟩).elim

/-- Least entries canonically fix unconstrained tracks and unused cells. -/
noncomputable def packed (A B R S : Set ℕ) (k : ℕ → ℕ) : ℕ → ℕ :=
  Diagonal.pick (track_total A B R S k)

theorem packed_spec (A B R S : Set ℕ) (k : ℕ → ℕ) :
    bits (packed A B R S k) 0 = A ∧ bits (packed A B R S k) 1 = B ∧
    bits (packed A B R S k) 2 = R ∧ bits (packed A B R S k) 3 = S ∧
    cutoff (packed A B R S k) = k := by
  have eq := Diagonal.pick_spec (track_total A B R S k)
  exact ⟨Set.ext fun j => (eq _).1 j rfl,
    Set.ext fun j => (eq _).2.1 j rfl,
    Set.ext fun j => (eq _).2.2.1 j rfl,
    Set.ext fun j => (eq _).2.2.2.1 j rfl,
    funext fun j => (eq _).2.2.2.2 j rfl⟩

@[simp] theorem bits_packed_zero (A B R S : Set ℕ) (k : ℕ → ℕ) :
    bits (packed A B R S k) 0 = A := (packed_spec A B R S k).1

@[simp] theorem bits_packed_one (A B R S : Set ℕ) (k : ℕ → ℕ) :
    bits (packed A B R S k) 1 = B := (packed_spec A B R S k).2.1

@[simp] theorem bits_packed_two (A B R S : Set ℕ) (k : ℕ → ℕ) :
    bits (packed A B R S k) 2 = R := (packed_spec A B R S k).2.2.1

@[simp] theorem bits_packed_three (A B R S : Set ℕ) (k : ℕ → ℕ) :
    bits (packed A B R S k) 3 = S := (packed_spec A B R S k).2.2.2.1

@[simp] theorem cutoff_packed (A B R S : Set ℕ) (k : ℕ → ℕ) :
    cutoff (packed A B R S k) = k := (packed_spec A B R S k).2.2.2.2

theorem packed_agree {A B R S A' B' R' S' : Set ℕ} {k k' : ℕ → ℕ} {n : ℕ}
    (he : ∀ i < n, (i ∈ A ↔ i ∈ A') ∧ (i ∈ B ↔ i ∈ B') ∧
      (i ∈ R ↔ i ∈ R') ∧ (i ∈ S ↔ i ∈ S') ∧ k i = k' i) :
    ∀ i < n, packed A B R S k i = packed A' B' R' S' k' i := by
  classical
  intro i hi
  have small {t j : ℕ} (e : i = Bases.cell t j) : j < n := by
    have d : j ≤ Bases.cell t j := by
      exact (Nat.le_add_left _ _).trans
        ((Nat.le_mul_self (t+j)).trans (Nat.le_add_right _ _))
    exact lt_of_le_of_lt d (e ▸ hi)
  unfold packed Diagonal.pick
  apply Nat.find_congr'
  intro b
  have coord (t : ℕ) {X X' : Set ℕ} (a : ∀ j < n, j ∈ X ↔ j ∈ X') :
      TrackBit t X i b ↔ TrackBit t X' i b :=
    forall_congr' fun j => imp_congr_right fun e => iff_congr Iff.rfl (a j (small e))
  exact and_congr (coord 0 fun j l => (he j l).1)
    (and_congr (coord 1 fun j l => (he j l).2.1)
      (and_congr (coord 2 fun j l => (he j l).2.2.1)
        (and_congr (coord 3 fun j l => (he j l).2.2.2.1)
          (forall_congr' fun j => imp_congr_right fun e => by rw [(he j (small e)).2.2.2.2]))))

theorem packed_mem (h : TransitiveZF M) {A B R S : Set ℕ} {k : ℕ → ℕ}
    (ha : A ∈ reals M) (hb : B ∈ reals M) (hr : R ∈ reals M) (hs : S ∈ reals M)
    (hk : MapCode M k) : MapCode M (packed A B R S k) := by
  have hd : Diagonal.BinaryTest M (TrackValue A B R S k) := by
    intro d i b hi hb'
    have j := (first M d).num h
    have coord (t : ℕ) : Definable M fun v : Env (d+1) =>
        i (drop v) = Bases.cell t (num (v 0)) :=
      (hi.lift.eq (numbered h (Term.param (nat_mem_model h t)) j)).congr fun _ _ => nat_inj.eq_iff
    have test (t : ℕ) (X : Set ℕ) (hx : X ∈ reals M) :
        Definable M fun v => TrackBit t X (i v) (b v) := by
      unfold TrackBit
      apply allNat h
      apply (coord t).imp
      have one : Definable M fun v : Env (d+1) => b (drop v) = 1 :=
        (hb'.lift.eq (Term.param (nat_mem_model h 1))).congr fun _ _ => nat_inj.eq_iff
      exact one.iff (FilterTest.digit j (Term.param hx))
    unfold TrackValue
    apply (test _ _ ha).and
    apply (test _ _ hb).and
    apply (test _ _ hr).and
    apply (test _ _ hs).and
    apply allNat h
    exact (coord 4).imp ((hb'.lift.eq (apply_number h hk j)).congr fun _ _ => nat_inj.eq_iff)
  have hz : Unary M (packed A B R S k) := fun i =>
    Diagonal.least h hd (track_total A B R S k) i
  exact hz.graph_mem h

theorem pack (h : TransitiveZF M) {A B R S : Set ℕ} {k : ℕ → ℕ}
    (ha : A ∈ reals M) (hb : B ∈ reals M) (hr : R ∈ reals M) (hs : S ∈ reals M)
    (hk : MapCode M k) :
    ∃ z : ℕ → ℕ, MapCode M z ∧ bits z 0 = A ∧ bits z 1 = B ∧ bits z 2 = R ∧
      bits z 3 = S ∧ cutoff z = k := by
  exact ⟨_,packed_mem h ha hb hr hs hk,packed_spec A B R S k⟩

end Idempotent_Ultrafilters.Universe.Rel.Profile
