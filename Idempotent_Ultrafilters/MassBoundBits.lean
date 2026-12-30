module

public import Idempotent_Ultrafilters.MassGoodTrial

/-! # Simultaneous readings of the base, answers and their row approximants -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set

open scoped Classical
variable {M : Set V} {H B : V} {w : V → ℝ} {v : Mixed.Family}

abbrev Member (B : V) := {b : V // b ∈ B}
abbrev Coord (B : V) := ℕ ⊕ Member B × Option ℕ
abbrev Sheet (B : V) := Coord B → Bool
abbrev Board (M : Set V) (B : V) := (Member (masks M) × Coord B) → Bool

theorem countable_member (h : TransitiveZF M) (hm : M.Countable) (mb : B ∈ M) :
    Countable (Member B) :=
  (hm.mono (show {b | b ∈ B} ⊆ M from fun _ hb => h.transitive mb hb)).to_subtype

noncomputable def read (M : Set V) (H B : V) (i : ℕ) (x : V) : Sheet B
  | .inl j => Decidable.decide (nat j ∈ x)
  | .inr (t,none) => Decidable.decide (ZFSet.pair ∅ t.val ∈ x)
  | .inr (t,some m) => Decidable.decide (x ∈ readAt (row M (coords M H) t.val m) i)

noncomputable def board (M : Set V) (H B : V) (i : ℕ) (x : V) : Board M B :=
  fun p => read M H B i (turn M H p.1.val x) p.2

def side (g : Member (masks M)) (a : Board M B) : Sheet B := fun j => a (g,j)

theorem side_continuous (g : Member (masks M)) : Continuous (side (B := B) g) :=
  continuous_pi fun _ => continuous_apply _

theorem read_active_of_ready (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M) (sub : B ⊆ H)
    (ready : ∀ t ∈ B, Ready M H B w t) (i : ℕ) (j : Coord B) :
    ZFSet.sep (fun x => read M H B i x j = true) (world M H) ∈ active M H B := by
  cases j with
  | inl a =>
    simp only [read,decide_eq_true_eq]
    exact bit_supported h (coords_mem h mh) (nat_coords M H a) (nat_coords M B a)
  | inr p =>
    obtain ⟨t,_|m⟩ := p
    · simp only [read,decide_eq_true_eq]
      exact bit_supported h (coords_mem h mh) (pair_coords (empty_mask h) (sub t.property))
        (pair_coords (empty_mask h) t.property)
    · let E := readAt (row M (coords M H) t.val m) i
      have he : E ∈ active M H B := (ready _ t.property m).2.1 i
      have e : ZFSet.sep (fun x => x ∈ E) (world M H) = E := by
        ext x
        rw [ZFSet.mem_sep]
        exact and_iff_right_of_imp (fun hx => (active_alg h mh mb).sub _ he hx)
      simp only [read,decide_eq_true_eq]
      exact e.symm ▸ he

theorem read_active (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M) (sub : B ⊆ H)
    (good : Good M H (family v) B w) (i : ℕ) (j : Coord B) :
    ZFSet.sep (fun x => read M H B i x j = true) (world M H) ∈ active M H B :=
  read_active_of_ready h mh mb sub good.2.1 i j

theorem board_active_of_ready (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M) (sub : B ⊆ H)
    (ready : ∀ t ∈ B, Ready M H B w t) (i : ℕ) (p : Member (masks M) × Coord B) :
    ZFSet.sep (fun x => board M H B i x p = true) (world M H) ∈ active M H B := by
  have e := turn_active h mh sub p.1.property (read_active_of_ready h mh mb sub ready i p.2)
  refine Eq.mp ?_ e
  apply congrArg (fun A => A ∈ active M H B)
  ext x
  simp only [mem_inverse,ZFSet.mem_sep,board]
  exact and_congr_right fun hx => and_iff_right (turn_into h mh p.1.property x hx)

theorem board_active (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M) (sub : B ⊆ H)
    (good : Good M H (family v) B w) (i : ℕ) (p : Member (masks M) × Coord B) :
    ZFSet.sep (fun x => board M H B i x p = true) (world M H) ∈ active M H B :=
  board_active_of_ready h mh mb sub good.2.1 i p

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
