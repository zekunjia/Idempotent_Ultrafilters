module

public import Idempotent_Ultrafilters.WordObstruction
public import Idempotent_Ultrafilters.AnalyticLimit

/-! # Analytic sound decisions and coherent families -/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

open Filter Set
open Selective (Bits Witness IsSelective supp Analytic)

def AnalyticMask (Γ : Mask → Set ℕ → Prop) : Prop :=
  ∃ Δ : Set ((Word → Bool) × Bits × Witness), IsClosed Δ ∧
    ∀ a y, Γ (support a) (supp y) ↔ ∃ z, (a,y,z) ∈ Δ

variable {R : Family} {p : Ultrafilter ℕ} {Γ : Mask → Bool → Set ℕ → Prop}

theorem AnalyticMask.pull {g : Mask → Set ℕ → Prop} (h : AnalyticMask g) :
    Analytic (fun a y => g (encode ⁻¹' supp a) (supp y)) := by
  obtain ⟨Δ,hc,he⟩ := h
  let f : Bits × Bits × Witness → (Word → Bool) × Bits × Witness :=
    fun q => (q.1 ∘ encode,q.2)
  have hf : Continuous f := (continuous_pi (fun i => (continuous_apply (encode i)).comp
    continuous_fst)).prodMk continuous_snd
  exact ⟨f ⁻¹' Δ,hc.preimage hf,fun a y => he (a ∘ encode) y⟩

theorem no_analytic_readout (hp : IsSelective p) (h : Coherent R) (hm : Meets R p)
    (hs : ∀ A b Y, Γ A b Y → SoundOn R A b Y)
    (hd : ∀ A, ∃ b Y, Y ∈ p ∧ Γ A b Y) :
    ¬ AnalyticMask (fun A => Γ A true) := by
  intro ha
  obtain ⟨v,hv,hi,he⟩ := h.idempotent hp.1 hm hs hd
  apply (Selective.analytic_limit (v := v) hp ha.pull ?_ hv).2 hi
  intro a
  rw [he]
  constructor
  · rintro ⟨Y,hy,hg⟩
    refine ⟨bits Y,?_⟩
    have e : supp (bits Y) = Y := support_bits _
    rw [e]
    exact ⟨hy,hg⟩
  · rintro ⟨y,hy,hg⟩
    exact ⟨supp y,hy,hg⟩

def DenseRule (Γ : Mask → Bool → Set ℕ → Prop) (D : Set ℕ) : Prop :=
  ∀ A X, X ⊆ D → X.Infinite → ∃ Y : Set ℕ, Y ⊆ X ∧ Y.Infinite ∧ ∃ b, Γ A b Y

/-- Every triple of tests is named by a real, together with a reservoir. -/
def menu (i : Word → ℕ) (S : Set ℕ) (k : ℕ) : Mask :=
  {s | Nat.pair k (i s) ∈ S}

def base (S : Set ℕ) := {n | Nat.pair 0 n ∈ S}

theorem menu_onto {i : Word → ℕ} (hi : Function.Injective i) (X : Set ℕ)
    (A B C : Mask) : ∃ S, base S = X ∧ menu i S 1 = A ∧ menu i S 2 = B ∧ menu i S 3 = C := by
  let S := {n : ℕ | match n.unpair.1 with
    | 0 => n.unpair.2 ∈ X
    | 1 => n.unpair.2 ∈ i '' A
    | 2 => n.unpair.2 ∈ i '' B
    | _ => n.unpair.2 ∈ i '' C}
  refine ⟨S,?_,?_,?_,?_⟩ <;> ext a <;>
    simp only [base,menu,S,mem_ofPred_eq,Nat.unpair_pair] <;> exact hi.mem_set_image

end Idempotent_Ultrafilters.Words
