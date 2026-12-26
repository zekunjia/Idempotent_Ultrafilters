module

public import Idempotent_Ultrafilters.Reading
public import Idempotent_Ultrafilters.WordImage
public import Idempotent_Ultrafilters.Avoidance

/-!
# An obstruction to arithmetic readout of coherent decisions

Soundness compares a decision with every occurrence on a support meeting
its domain infinitely often. Meeting the deciding sets is an explicit
hypothesis, distinct from their density.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

def SoundOn (R : Family) (A : Mask) (b : Bool) (Y : Set ℕ) : Prop :=
  ∀ c Z, Occurs R A c Z → (Y ∩ Z).Infinite → b = c

variable {R : Family} {p : Ultrafilter ℕ} {Γ : Mask → Bool → Set ℕ → Prop}

def Readout (p : Ultrafilter ℕ) (Γ : Mask → Bool → Set ℕ → Prop) (H : Set ℕ) : Prop :=
  ∃ Y ∈ p, Γ (encode ⁻¹' H) true Y

theorem Coherent.idempotent (h : Coherent R) (hf : Free p) (hm : Meets R p)
    (hs : ∀ A b Y, Γ A b Y → SoundOn R A b Y)
    (hd : ∀ A, ∃ b Y, Y ∈ p ∧ Γ A b Y) :
    ∃ v : Ultrafilter ℕ, Free v ∧ Idempotent v ∧ ∀ H : Set ℕ, H ∈ v ↔ Readout p Γ H := by
  obtain ⟨q,hq,hl,_,hsec⟩ := h.read hf hm
  obtain ⟨hv,hi⟩ := image_idempotent (by rwa [hl] : Free (q.map lo)) hsec
  refine ⟨_,hv,hi,fun H => ?_⟩
  let A := encode ⁻¹' H
  change A ∈ q ↔ ∃ Y ∈ p, Γ A true Y
  obtain ⟨_,hy,_,I,S,ha,rfl,⟨a,he⟩,_⟩ := hm Set.univ Filter.univ_mem A A A
  have ho : Occurs R A (S.bit a) (Set.range S.y) := ⟨I,S,ha,rfl,a,rfl,.inl he.symm⟩
  rw [hq,h.read_bit hf hy ho]
  constructor
  · intro hb
    obtain ⟨b,Y,hY,hg⟩ := hd A
    have heq := hs A b Y hg _ _ ho (intersect_infinite hf hY hy)
    exact ⟨Y,hY,heq.trans hb ▸ hg⟩
  · rintro ⟨Y,hY,hg⟩
    exact (hs A true Y hg _ _ ho (intersect_infinite hf hY hy)).symm

theorem no_arithmetic_readout (hp : PPoint p) (h : Coherent R) (hm : Meets R p)
    (hs : ∀ A b Y, Γ A b Y → SoundOn R A b Y)
    (hd : ∀ A, ∃ b Y, Y ∈ p ∧ Γ A b Y) :
    ¬ ArithReducible p (Readout p Γ) := by
  obtain ⟨v,hv,hi,e⟩ := h.idempotent hp.1 hm hs hd
  have eq : Readout p Γ = fun H => H ∈ v := funext fun H => propext (e H).symm
  rw [eq]
  exact (simultaneous_avoidance.2 p hp).2 v hv hi

end Idempotent_Ultrafilters.Words
