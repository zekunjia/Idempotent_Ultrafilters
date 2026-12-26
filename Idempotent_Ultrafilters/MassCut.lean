module

public import Idempotent_Ultrafilters.UniverseDiagonal

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

/-! # Rational cuts of nonnegative charges -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

noncomputable def frac (i j : ℕ) : ℝ := (i : ℝ) / ((j : ℝ) + 1)

theorem between {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    ∃ i j : ℕ, x < frac i j ∧ frac i j < y := by
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
  have p : 0 < (j : ℝ) + 1 := by positivity
  let r := x * (j + 1 : ℝ)
  refine ⟨⌊r⌋₊ + 1,j,?_⟩
  unfold frac
  rw [lt_div_iff₀ p,div_lt_iff₀ p,Nat.cast_add,Nat.cast_one]
  refine ⟨Nat.lt_floor_add_one r,?_⟩
  have e := Nat.floor_le (show 0 ≤ r from mul_nonneg hx p.le)
  have g := (div_lt_iff₀ p).mp hj
  dsimp [r] at *
  linarith

theorem frac_lt_frac {i j k l : ℕ} :
    frac i j < frac k l ↔ i * (l + 1) < k * (j + 1) := by
  rw [frac,frac,div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast

theorem lt_iff {x y : ℝ} (hx : 0 ≤ x) :
    x < y ↔ ∃ i j, ¬ frac i j < x ∧ frac i j < y := by
  constructor
  · intro e
    obtain ⟨i,j,a,b⟩ := between hx e
    exact ⟨i,j,a.not_gt,b⟩
  · rintro ⟨_,_,a,b⟩
    exact lt_of_le_of_lt (not_lt.mp a) b

/-- A numerical weight is represented by its strict lower comparisons;
the ambient real is not an element of the model. -/
structure Cut (M : Set V) {k : ℕ} (f : Env k → ℝ) : Prop where
  nonneg : ∀ v, (∀ i, v i ∈ M) → 0 ≤ f v
  lower : ∀ {l} (σ : Fin k → Fin l) {i j : Env l → ℕ}, Number M i → Number M j →
    Definable M fun v => frac (i v) (j v) < f (v ∘ σ)

variable {k : ℕ} {f g : Env k → ℝ} {i j : Env k → ℕ}

theorem Cut.reindex (c : Cut M f) {l : ℕ} (σ : Fin k → Fin l) :
    Cut M fun v => f (v ∘ σ) where
  nonneg v hv := c.nonneg (v ∘ σ) (fun _ => hv _)
  lower τ _ _ a b := c.lower (τ ∘ σ) a b

theorem Cut.weaken (c : Cut M f) : Cut M fun v : Env (k+1) => f (drop v) :=
  c.reindex Fin.succ

theorem Cut.lt (cf : Cut M f) (cg : Cut M g) (h : TransitiveZF M) :
    Definable M fun v => f v < g v := by
  have d : Definable M fun v => ∃ a b, ¬ frac a b < f v ∧ frac a b < g v := by
    apply exNat h
    apply exNat h
    have a := ((first M k).num h).lift
    have b := (first M (k+1)).num h
    exact (cf.weaken.weaken.lower id a b).neg.and (cg.weaken.weaken.lower id a b)
  exact d.congr fun v hv => (lt_iff (cf.nonneg v hv)).symm

theorem Cut.fraction (h : TransitiveZF M) (hi : Number M i) (hj : Number M j) :
    Cut M fun v => frac (i v) (j v) where
  nonneg _ _ := by unfold frac; positivity
  lower σ _ _ a b := by
    have e := (times h a (Number.succ (hj.reindex σ) h)).mem
      (times h (hi.reindex σ) (Number.succ b h))
    exact e.congr fun _ _ => nat_mem.trans frac_lt_frac.symm

end Idempotent_Ultrafilters.Universe.Mass
