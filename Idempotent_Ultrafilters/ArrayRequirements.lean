module

public import Idempotent_Ultrafilters.AnalyticArrays

/-! # Coding simultaneous density requirements by one real -/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

open Filter Set
open Selective (IsSelective)

def MeetsDenseOn (D : Set ℕ) :=
  ∀ P : Set ℕ → Set (Set ℕ),
    (∀ A X : Set ℕ, X.Infinite → ∃ Y ∈ P A, Y.Infinite ∧ Y ⊆ X) →
    ∃ p : Ultrafilter ℕ, IsSelective p ∧ D ∈ p ∧ ∀ A, ∃ Y ∈ p, Y ∈ P A

variable {D : Set ℕ} {Γ : Mask → Bool → Set ℕ → Prop} {R : Family}

theorem two_way {X A : Set ℕ} (h : X.Infinite) :
    (X ∩ A).Infinite ∨ (X ∩ Aᶜ).Infinite := by
  by_cases e : (X ∩ A).Finite
  · right
    apply (h.sdiff e).mono
    intro n hx
    exact ⟨hx.1,fun ht => hx.2 ⟨hx.1,ht⟩⟩
  · exact Or.inl e

theorem disallow_complement {p : Ultrafilter ℕ} {X Y : Set ℕ} (hx : X ∈ p) (hy : Y ∈ p) :
    ¬ Y ⊆ Xᶜ := fun hs => (Ultrafilter.compl_mem_iff_notMem.mp (mem_of_superset hy hs)) hx

theorem no_dense_analytic (hm : MeetsDenseOn D) (ht : Total R) (hc : Coherent R)
    (hs : ∀ A b Y, Γ A b Y → SoundOn R A b Y) (hd : DenseRule Γ D) :
    ¬ AnalyticMask (fun A => Γ A true) := by
  obtain ⟨i,hi⟩ := exists_injective_nat Word
  let P (S : Set ℕ) : Set (Set ℕ) := {Y |
    (Y ⊆ (base S)ᶜ ∨ Y ∈ Front R (base S) (menu i S 1) (menu i S 2) (menu i S 3)) ∧
    (Y ⊆ Dᶜ ∨ ∃ Z : Set ℕ, Y ⊆ Z ∧ ∃ b, Γ (menu i S 1) b Z)}
  have dense (A X : Set ℕ) (hx : X.Infinite) : ∃ Y ∈ P A, Y.Infinite ∧ Y ⊆ X := by
    have aux : ∃ Z : Set ℕ, Z.Infinite ∧ Z ⊆ X ∧
        (Z ⊆ Dᶜ ∨ ∃ b, Γ (menu i A 1) b Z) := by
      rcases two_way (A := D) hx with h|h
      · obtain ⟨Z,hsub,hz,hg⟩ := hd (menu i A 1) _ inter_subset_right h
        exact ⟨Z,hz,hsub.trans inter_subset_left,Or.inr hg⟩
      · exact ⟨_,h,inter_subset_left,Or.inl inter_subset_right⟩
    obtain ⟨Z,hz,hsub,hg⟩ := aux
    have secd (Y : Set ℕ) (hy : Y ⊆ Z) : Y ⊆ Dᶜ ∨ ∃ W : Set ℕ, Y ⊆ W ∧ ∃ b, Γ (menu i A 1) b W :=
      hg.imp (fun hh => hy.trans hh) (fun hh => ⟨Z,hy,hh⟩)
    rcases two_way (A := base A) hz with h|h
    · obtain ⟨Y,hf,hy,he⟩ :=
        ht.dense (menu i A 1) (menu i A 2) (menu i A 3) h inter_subset_right
      exact ⟨Y,⟨.inr hf,secd Y (he.trans inter_subset_left)⟩,hy,
        he.trans (inter_subset_left.trans hsub)⟩
    · exact ⟨_,⟨.inl inter_subset_right,secd _ inter_subset_left⟩,h,inter_subset_left.trans hsub⟩
  obtain ⟨p,hp,hD,hmeet⟩ := hm P dense
  apply no_analytic_readout hp hc _ hs
  · intro A
    obtain ⟨S,_,ha,_⟩ := menu_onto hi ∅ A ∅ ∅
    obtain ⟨Y,hy,hY⟩ := hmeet S
    obtain ⟨Z,hz,b,hg⟩ := hY.2.resolve_left (disallow_complement hD hy)
    exact ⟨b,Z,mem_of_superset hy hz,ha ▸ hg⟩
  · intro X hx A B C
    obtain ⟨S,rfl,rfl,rfl,rfl⟩ := menu_onto hi X A B C
    obtain ⟨Y,hy,hY⟩ := hmeet S
    exact ⟨Y,hy,hY.1.resolve_left (disallow_complement hx hy)⟩

end Idempotent_Ultrafilters.Words
