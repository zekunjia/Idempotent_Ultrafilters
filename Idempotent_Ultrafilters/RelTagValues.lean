module

public import Idempotent_Ultrafilters.RelTagCode

/-! # Reading tags and padding from individual sample digits -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile.Tag

open ForcingName Set

open Words Law MeasureTheory Filter
open scoped Classical
variable {M : Set V} {A R Y : Set ℕ} {s t : Sample} (f : ℕ → ℕ)

theorem pad_zero (a : Bool) (z : Sample) : 0 ∈ padded a z ↔ a = true := by
  simp [padded]

theorem pad_succ (a : Bool) (z : Sample) (i : ℕ) :
    i+1 ∈ padded a z ↔ i+i ∈ raw z := by
  simp only [padded,mem_ofPred_eq,Nat.succ_ne_zero,ite_false,even_bit]

theorem tail_bit (s : Sample) (i m : ℕ) :
    reading f i s m = s.2 i ↔
      (let j := f (Bases.cell i m); j+j+1 ∈ raw s ↔ i+i+1 ∈ raw s) := by
  simp only [odd_bit,reading]
  exact Bool.eq_iff_iff

theorem check_values {J : Mixed.Family} (hz : raw s ∈ J) (a : Bool) :
    Check f J (padded a s) (agreement (tagged f) s) := by
  rw [Check,read_header]
  refine ⟨hz,pad_succ a s,fun i m => ?_⟩
  rw [agreement_cell,tagged,ite_eq_right (Nat.succ_ne_zero _)]
  exact tail_bit f s i (m+1)

end Idempotent_Ultrafilters.Universe.Rel.Profile.Tag
