module

public import Idempotent_Ultrafilters.ReflectStages
public import Idempotent_Ultrafilters.MassCharge

/-! # Finite set identities and the symmetric-difference bound for charges -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName
open scoped symmDiff

variable {M : Set V} {A B C D X : V} {w : V → ℝ}

theorem internal_symm (h : TransitiveZF M) (ha : A ∈ M) (hb : B ∈ M) : A ∆ B ∈ M :=
  Reflection.union_mem h (internal_diff h ha hb) (internal_diff h hb ha)

theorem mem_symm {z : V} : z ∈ A ∆ B ↔ (z ∈ A ∧ z ∉ B) ∨ (z ∈ B ∧ z ∉ A) :=
  ZFSet.mem_union.trans (or_congr ZFSet.mem_sdiff ZFSet.mem_sdiff)

namespace Charge

variable (hw : Charge M X w) (h : TransitiveZF M)

include hw h

theorem empty : w ∅ = 0 := by
  have e := hw.add ∅ h.empty ∅ h.empty (by simp)
  have eq : (∅ : V) ∪ ∅ = ∅ := by ext; simp
  rw [eq] at e
  linarith

theorem split (ha : A ∈ M) (hb : B ∈ M) : w A = w (A ∩ B) + w (A \ B) := by
  have e : (A ∩ B) ∪ (A \ B) = A := by
    ext z
    simp only [ZFSet.mem_union,ZFSet.mem_inter,ZFSet.mem_sdiff]
    tauto
  exact (congrArg w e.symm).trans
    (hw.add _ (internal_inter h ha hb) _ (internal_diff h ha hb) fun _ m n =>
      (ZFSet.mem_sdiff.mp n).2 (ZFSet.mem_inter.mp m).2)

theorem diff_eq (ha : A ∈ M) (hb : B ∈ M) :
    w (A \ B) = w A - w (A ∩ B) := by
  linarith [hw.split h ha hb]

theorem diff_of_subset (ha : A ∈ M) (hb : B ∈ M) (sub : B ⊆ A) :
    w (A \ B) = w A - w B := by
  rw [hw.diff_eq h ha hb,ZFSet.inter_eq_right_of_subset sub]

theorem mono (ha : A ∈ M) (hb : B ∈ M) (sub : A ⊆ B) : w A ≤ w B := by
  have n := (hw.bounded _ (internal_diff h hb ha)).1
  rwa [hw.diff_of_subset h hb ha sub,sub_nonneg] at n

theorem inclusion_exclusion (ha : A ∈ M) (hb : B ∈ M) :
    w (A ∪ B) + w (A ∩ B) = w A + w B := by
  have e : A ∪ B = (A \ B) ∪ B := by
    ext z
    simp only [ZFSet.mem_union,ZFSet.mem_sdiff]
    tauto
  rw [e,hw.add _ (internal_diff h ha hb) _ hb (fun _ m => (ZFSet.mem_sdiff.mp m).2),
    hw.diff_eq h ha hb]
  ring

theorem union_le (ha : A ∈ M) (hb : B ∈ M) : w (A ∪ B) ≤ w A + w B := by
  linarith [hw.inclusion_exclusion h ha hb,(hw.bounded _ (internal_inter h ha hb)).1]

theorem diff_mono (ha : A ∈ M) (hb : B ∈ M) (hc : C ∈ M) (hd : D ∈ M)
    (ac : A ⊆ C) (db : D ⊆ B) : w (A \ B) ≤ w (C \ D) := by
  apply hw.mono h (internal_diff h ha hb) (internal_diff h hc hd)
  intro z hz
  obtain ⟨za,nb⟩ := ZFSet.mem_sdiff.mp hz
  exact ZFSet.mem_sdiff.mpr ⟨ac za,fun zd => nb (db zd)⟩

theorem symm_eq (ha : A ∈ M) (hb : B ∈ M) :
    w (A ∆ B) = w (A \ B) + w (B \ A) :=
  hw.add _ (internal_diff h ha hb) _ (internal_diff h hb ha)
    fun _ e f => (ZFSet.mem_sdiff.mp e).2 (ZFSet.mem_sdiff.mp f).1

theorem abs_sub_le (ha : A ∈ M) (hb : B ∈ M) :
    |w A - w B| ≤ w (A ∆ B) := by
  have comm : B ∩ A = A ∩ B := by ext z; simp [and_comm]
  have sb := hw.split h hb ha
  rw [comm] at sb
  rw [hw.symm_eq h ha hb,abs_le]
  constructor <;> linarith [hw.split h ha hb,(hw.bounded _ (internal_diff h ha hb)).1,
    (hw.bounded _ (internal_diff h hb ha)).1]

theorem triangle (ha : A ∈ M) (hb : B ∈ M) (hc : C ∈ M) :
    w (A ∆ C) ≤ w (A ∆ B) + w (B ∆ C) := by
  have ab := internal_symm h ha hb
  have bc := internal_symm h hb hc
  refine le_trans (hw.mono h (internal_symm h ha hc) (Reflection.union_mem h ab bc) ?_)
    (hw.union_le h ab bc)
  intro z hz
  rw [mem_symm] at hz
  rw [ZFSet.mem_union,mem_symm,mem_symm]
  tauto

end Charge

end Idempotent_Ultrafilters.Universe.Mass
