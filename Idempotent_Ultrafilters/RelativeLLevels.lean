module

public import Idempotent_Ultrafilters.RelativeLStep
public import Idempotent_Ultrafilters.UniverseCollection

/-! # Constructible levels relative to a transitive seed -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.RelativeL

open ForcingName Set

variable {M N : Set V}

variable {R a b x Y : V}

/-- Indexing by sets avoids choosing representatives for the ordinals.
Only ordinal indices are used in the inner model. -/
noncomputable def level (R : V) : V → V :=
  ZFSet.mem_wf.fix fun a ih =>
    R ∪ ZFSet.sUnion (ZFSet.range fun b : {z : V // z ∈ a} => step (ih b.val b.property))

theorem mem_level : x ∈ level R a ↔ x ∈ R ∨ ∃ b ∈ a, x ∈ step (level R b) := by
  unfold level
  rw [WellFounded.fix_eq,ZFSet.mem_union,ZFSet.mem_sUnion]
  apply or_congr_right
  constructor
  · rintro ⟨u,hu,hx⟩
    obtain ⟨b,rfl⟩ := ZFSet.mem_range.mp hu
    exact ⟨b,b.property,hx⟩
  · rintro ⟨b,hb,hx⟩
    exact ⟨_,ZFSet.mem_range.mpr ⟨⟨b,hb⟩,rfl⟩,hx⟩

theorem level_mono (R : V) (hab : a ⊆ b) : level R a ⊆ level R b := by
  intro x hx
  refine mem_level.mpr ((mem_level.mp hx).imp_right ?_)
  rintro ⟨c,hc,ec⟩
  exact ⟨c,hab hc,ec⟩

end Idempotent_Ultrafilters.Universe.RelativeL
