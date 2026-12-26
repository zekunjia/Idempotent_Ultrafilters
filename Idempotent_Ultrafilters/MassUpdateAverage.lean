module

public import Idempotent_Ultrafilters.MassActiveTurn

/-! # Averaged updates that leave the old active coordinates unchanged -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName
open scoped symmDiff

variable {M : Set V} {H B : V} {w : V → ℝ}

/-- A simultaneous success on every translate of an update gives a
lower bound on the new charge. Averaging preserves the old active law
because each translated old event still depends only on old coordinates. -/
theorem average_update (h : TransitiveZF M) (mh : H ∈ M) (sub : B ⊆ H)
    (hw : Charge M (world M H) w) (iv : Invariant M H B w)
    {Γ : V} (sg : Γ ⊆ masks M) (fg : FiniteV Γ) (ne : ∅ ∈ Γ)
    (cl : ∀ g ∈ Γ, ∀ j ∈ Γ, g ∆ j ∈ Γ)
    {f : V → V} (df : Endomap M f)
    (hf : ∀ x ∈ world M H, f x ∈ world M H ∧ f x ∩ coords M B = x ∩ coords M B) :
    ∃ v, Charge M (world M H) v ∧ (∀ A ∈ active M H B, v A = w A) ∧
      (∀ g ∈ Γ, ∀ A, v (inverse (world M H) (turn M H g) A) = v A) ∧
      ∀ A ∈ M, ∀ D ∈ M,
        (∀ x ∈ A, x ∈ world M H ∧ ∀ g ∈ Γ, turn M H g (f x) ∈ D) → w A ≤ v D := by
  have mx := world_mem h mh
  have update := hw.push h mx df (fun x hx => (hf x hx).1)
  obtain ⟨v,hv,inv,_,eq,low⟩ := update.average h mx fg ⟨_,ne⟩ (turn M H)
    (fun _ hg => turn_map h mh (sg hg)) (fun _ hg => turn_into h mh (sg hg))
    (fun g hg => ⟨fun j => g ∆ j,translate_bijOn cl hg,
      fun _ hj x _ => turn_comp h (sg hg) (sg hj) x⟩)
  refine ⟨v,hv,?_,inv,?_⟩
  · intro A ha
    apply eq
    intro g hg
    have old := turn_active h mh sub (sg hg) ha
    have dep := (mem_supported.mp old).2
    rw [push_eq,← iv g (sg hg) A ha]
    apply congrArg w
    ext x
    rw [mem_inverse]
    constructor
    · rintro ⟨hx,hfx⟩
      exact (dep _ (hf x hx).1 _ hx (hf x hx).2).mp hfx
    · intro e
      have hx := (mem_inverse.mp e).1
      exact ⟨hx,(dep _ (hf x hx).1 _ hx (hf x hx).2).mpr e⟩
  · intro A ma D md hit
    apply low
    intro g hg
    have mt := Endomap.closed (inverse_internal h mx (turn_map h mh (sg hg))) md
    rw [push_eq]
    apply hw.mono h ma (Endomap.closed (inverse_internal h mx df) mt)
    intro x hx
    obtain ⟨ex,good⟩ := hit x hx
    exact mem_inverse.mpr ⟨ex,mem_inverse.mpr ⟨(hf x ex).1,good g hg⟩⟩

end Idempotent_Ultrafilters.Universe.Mass
