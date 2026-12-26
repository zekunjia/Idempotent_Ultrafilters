module

public import Idempotent_Ultrafilters.RelTagValues

/-! # Soundness of closed signs under tagged decoding -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile.Tag

open ForcingName Set

open Words Law MeasureTheory Filter
open scoped Classical
variable {M : Set V} {A R Y : Set ℕ} {s t : Sample} (f : ℕ → ℕ)

variable {f} {J : Bool → Mixed.Family} {K : Bool → V}

variable {F : Words.Family}

def Correct (M : Set V) (f : ℕ → ℕ) (J : Bool → Mixed.Family) (F : Words.Family) :=
  ∀ b, ∀ z, raw z ∈ J b → ∀ Y ∈ reals M, Realizes (reading f) z Y →
    SoundOn F (support z.1) b Y

theorem Represents.sound (e : Represents M K f J) (ok : Correct M f J F) :
    ArraySound M K F := by
  intro b A ma R mr u Y my yi tail
  obtain ⟨mem,mask,agree⟩ := (e b A ma R mr).mp u
  obtain ⟨s,hs⟩ := raw_onto (header R)
  rw [← hs] at mem mask agree
  have id : Arrays.mask A = support s.1 := by
    ext w
    change encode w ∈ A ↔ _
    have p := lo_lt_encode w
    have v := (mask (encode w - 1)).trans (even_bit s _)
    rwa [show encode w - 1 + 1 = encode w by omega,decode_encode] at v
  rw [id]
  apply ok b s mem Y my
  refine ⟨yi,fun i => ?_⟩
  obtain ⟨k,hk⟩ := tail i
  refine ⟨k+1,fun m hm n => ?_⟩
  cases m with
  | zero => omega
  | succ m =>
    exact (tail_bit f s i (m+1)).mpr ((agree i m).mp (hk _ hm (by omega)))

end Idempotent_Ultrafilters.Universe.Rel.Profile.Tag
