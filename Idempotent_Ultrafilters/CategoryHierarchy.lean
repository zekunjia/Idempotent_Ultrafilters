module

public import Idempotent_Ultrafilters.Category
public import Mathlib.Data.Fintype.Powerset

/-!
# Bounded-height constructions on subsets of the natural numbers

A level uses one common finite bound on the heights of all children of a
countable union or intersection. The atom class distinguishes cylinders
from arbitrary finite decisions. The two choices generate the same families
after taking the union over all finite heights.
-/

@[expose] public section

open Set Filter

namespace Idempotent_Ultrafilters.Cantor

abbrev Family := Set (Set ℕ)

/-- Branching is countable, while the depth is bounded by the natural index. -/
inductive Layer (B : Family → Prop) : ℕ → Family → Prop where
  | base {D : Family} (h : B D) : Layer B 0 D
  | sup {r : ℕ} {D : ℕ → Family} (h : ∀ i, Layer B r (D i)) :
      Layer B (r+1) {x | ∃ i, x ∈ D i}
  | inf {r : ℕ} {D : ℕ → Family} (h : ∀ i, Layer B r (D i)) :
      Layer B (r+1) {x | ∀ i, x ∈ D i}

def FiniteHeight (B : Family → Prop) (D : Family) : Prop := ∃ r, Layer B r D

def cylinder (s : Set ℕ) (k : ℕ) : Family :=
  {x | ∀ i < k, i ∈ x ↔ i ∈ s}

def Cylinder (D : Family) : Prop := ∃ s k, D = cylinder s k

def FiniteTest (D : Family) : Prop :=
  ∃ k, ∀ x y : Set ℕ, (∀ i < k, i ∈ x ↔ i ∈ y) → (x ∈ D ↔ y ∈ D)

def Arithmetic : Family → Prop := FiniteHeight FiniteTest

def bits (x : ℕ → Bool) : Set ℕ := {i | x i = true}

def large (U : Ultrafilter ℕ) : Family := {x | x ∈ U}

variable {r s : ℕ} {B B' : Family → Prop} {D F : Family}

theorem Layer.step (h : Layer B r D) : Layer B (r+1) D := by
  simpa using (Layer.sup (D := fun _ => D) (fun _ => h))

theorem Layer.pad (h : Layer B r D) (hs : r ≤ s) : Layer B s D := by
  induction hs with
  | refl => exact h
  | step _ ih => exact ih.step

theorem Layer.relax (h : Layer B r D) (hb : ∀ A, B A → B' A) : Layer B' r D := by
  induction h with
  | base h => exact .base (hb _ h)
  | sup _ ih => exact .sup ih
  | inf _ ih => exact .inf ih

theorem Layer.shift (h : Layer B r D) (hb : ∀ A, B A → Layer B' 1 A) :
    Layer B' (r+1) D := by
  induction h with
  | base h => exact hb _ h
  | sup _ ih => exact .sup ih
  | inf _ ih => exact .inf ih

theorem FiniteHeight.union (h : FiniteHeight B D) (g : FiniteHeight B F) :
    FiniteHeight B (D ∪ F) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := g
  let G := fun n : ℕ => if n = 0 then D else F
  have hG : ∀ n, Layer B (max a b) (G n) := by
    intro n
    dsimp [G]
    split
    · exact ha.pad (le_max_left _ _)
    · exact hb.pad (le_max_right _ _)
  have e : D ∪ F = {x | ∃ i, x ∈ G i} := by
    ext x
    constructor
    · rintro (hx|hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
    · rintro ⟨i, hi⟩
      by_cases hi0 : i = 0
      · exact .inl (by simpa [G, hi0] using hi)
      · exact .inr (by simpa [G, hi0] using hi)
  exact ⟨_, e.symm ▸ Layer.sup hG⟩

theorem FiniteHeight.inter (h : FiniteHeight B D) (g : FiniteHeight B F) :
    FiniteHeight B (D ∩ F) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := g
  let G := fun n : ℕ => if n = 0 then D else F
  have hG : ∀ n, Layer B (max a b) (G n) := by
    intro n
    dsimp [G]
    split
    · exact ha.pad (le_max_left _ _)
    · exact hb.pad (le_max_right _ _)
  have e : D ∩ F = {x | ∀ i, x ∈ G i} := by
    ext x
    constructor
    · rintro ⟨hx, hy⟩ i
      dsimp [G]
      split <;> assumption
    · intro h
      exact ⟨h 0, h 1⟩
  exact ⟨_, e.symm ▸ Layer.inf hG⟩

theorem Cylinder.finiteTest (h : Cylinder D) : FiniteTest D := by
  obtain ⟨s, k, rfl⟩ := h
  refine ⟨k, fun x y hxy => ?_⟩
  exact ⟨fun hx i hi => (hxy i hi).symm.trans (hx i hi),
         fun hy i hi => (hxy i hi).trans (hy i hi)⟩

theorem FiniteTest.layer_one (h : FiniteTest D) : Layer Cylinder 1 D := by
  classical
  obtain ⟨k, hk⟩ := h
  by_cases h₀ : D.Nonempty
  · obtain ⟨e, he⟩ := exists_surjective_nat (Set (Fin k))
    let X (n : ℕ) : Set ℕ := {i | ∃ hi : i < k, (⟨i, hi⟩ : Fin k) ∈ e n}
    obtain ⟨a, ha⟩ := h₀
    let Y (n : ℕ) := if X n ∈ D then X n else a
    have good (n) : Y n ∈ D := by
      unfold Y
      split <;> assumption
    have hD : D = {x | ∃ n, x ∈ cylinder (Y n) k} := by
      ext x
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := he {i | (i : Fin k).val ∈ x}
        have hxn : x ∈ cylinder (X n) k := by
          intro i hi
          simp [X, hn, hi]
        have hnD := (hk x (X n) hxn).mp hx
        exact ⟨n, by simpa [Y, hnD] using hxn⟩
      · rintro ⟨n, hn⟩
        exact (hk x (Y n) hn).mpr (good n)
    rw [hD]
    exact .sup fun n => .base ⟨Y n, k, rfl⟩
  · let Y (n : ℕ) : Set ℕ := {n}
    have hD : D = {x | ∀ n, x ∈ cylinder (Y n) 1} := by
      ext x
      constructor
      · intro hx
        exact (h₀ ⟨x, hx⟩).elim
      · intro hx
        have hzero := (hx 0 0 Nat.zero_lt_one).mpr rfl
        exact ((show 0 ∉ Y 1 by simp [Y]) ((hx 1 0 Nat.zero_lt_one).mp hzero)).elim
    rw [hD]
    exact .inf fun n => .base ⟨Y n, 1, rfl⟩

theorem arithmetic_iff_cylinders : Arithmetic D ↔ FiniteHeight Cylinder D := by
  constructor
  · rintro ⟨r, h⟩
    exact ⟨_, h.shift fun _ h' => h'.layer_one⟩
  · rintro ⟨r, h⟩
    exact ⟨_, h.relax fun _ h' => h'.finiteTest⟩

theorem FiniteTest.isOpen (h : FiniteTest D) : IsOpen (bits ⁻¹' D) := by
  obtain ⟨k, hk⟩ := h
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  refine ⟨Set.pi (Finset.range k : Set ℕ) (fun i => {x i}), ?_, ?_, ?_⟩
  · intro y hy
    apply (hk (bits x) (bits y) ?_).mp hx
    intro i hi
    have e : y i = x i := hy i (Finset.mem_range.mpr hi)
    simp [bits, e]
  · exact isOpen_set_pi (Finset.range k).finite_toSet fun _ _ => isOpen_discrete _
  · exact fun i _ => rfl

theorem Arithmetic.borel (h : Arithmetic D) : @MeasurableSet _ (borel _) (bits ⁻¹' D) := by
  borelize (ℕ → Bool)
  obtain ⟨_, h⟩ := h
  induction h with
  | base h => exact h.isOpen.measurableSet
  | @sup _ D _ ih =>
    have e : bits ⁻¹' {x | ∃ i, x ∈ D i} = ⋃ i, bits ⁻¹' D i := by ext; simp
    rw [e]
    exact MeasurableSet.iUnion ih
  | @inf _ D _ ih =>
    have e : bits ⁻¹' {x | ∀ i, x ∈ D i} = ⋂ i, bits ⁻¹' D i := by ext; simp
    rw [e]
    exact MeasurableSet.iInter ih

theorem Arithmetic.baire (h : Arithmetic D) : BaireMeasurableSet (bits ⁻¹' D) := by
  borelize (ℕ → Bool)
  exact h.borel.baireMeasurableSet

theorem not_arithmetic {U : Ultrafilter ℕ} (hf : Free U) : ¬ Arithmetic (large U) :=
  fun h => not_baire hf h.baire

theorem not_finite_height {U : Ultrafilter ℕ} (hf : Free U) :
    ¬ FiniteHeight Cylinder (large U) := fun h => not_arithmetic hf (arithmetic_iff_cylinders.mpr h)

end Idempotent_Ultrafilters.Cantor
