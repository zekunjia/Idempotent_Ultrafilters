module

public import Idempotent_Ultrafilters.MeetDense
public import Idempotent_Ultrafilters.SoundBits
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import all Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # From Borel witnesses to an obstruction on a reservoir -/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

open MeasureTheory Set
open Selective (Bits Witness supp)

theorem dense_obstruction {R : Family} {D : Set ℕ} {r : Bases.OrderRel}
    (h : Bases.Short r) (hi : D.Infinite) (ht : Total R) (hc : Coherent R)
    {Γ : Mask → Bool → Set ℕ → Prop} (hs : ∀ A b Y, Γ A b Y → SoundOn R A b Y)
    (hd : DenseRule Γ D) : ¬ AnalyticMask (fun A => Γ A true) :=
  no_dense_analytic (fun P hP => Selective.meet_dense h P hP D hi) ht hc hs hd

theorem analytic_of_range {Γ : Mask → Set ℕ → Prop}
    (h : AnalyticSet {z : (Word → Bool) × Bits | Γ (support z.1) (supp z.2)}) :
    AnalyticMask Γ := by
  rw [AnalyticSet] at h
  rcases h with h|⟨f,hf,he⟩
  · refine ⟨∅,isClosed_empty,fun a y => ?_⟩
    have hn : (a,y) ∉ {z : (Word → Bool) × Bits | Γ (support z.1) (supp z.2)} :=
      h ▸ notMem_empty _
    exact iff_of_false hn fun ⟨_,hm⟩ => hm
  · refine ⟨{z | f z.2.2 = (z.1,z.2.1)},isClosed_eq (hf.comp continuous_snd.snd)
      (continuous_fst.prodMk continuous_snd.fst),fun a y => ?_⟩
    change (a,y) ∈ {z : (Word → Bool) × Bits | Γ (support z.1) (supp z.2)} ↔ _
    rw [← he]
    rfl

end Idempotent_Ultrafilters.Words
