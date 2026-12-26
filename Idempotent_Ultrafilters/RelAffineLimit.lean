module

public import Idempotent_Ultrafilters.RelRegularBoth
public import Idempotent_Ultrafilters.RelBoxXor
public import Idempotent_Ultrafilters.RelSimulation

/-!
# Transferring a limit through agreement at local points

The symmetric difference between the membership traces at two local
points reads the limit on their difference. This both detects
nonconstant rows and verifies the new ultrafilter presentation.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set
open scoped symmDiff

variable {M : Set V} {p v : Mixed.Family} {f g : ℕ → Mixed.Family}

theorem Limits.variation (he : Limits M p v f) (h : TransitiveZF M)
    (ip : IsUF M p) (hv : IsUF M v) (hf : Seq M f) {x z : Set ℕ}
    (mx : x ∈ reals M) (mz : z ∈ reals M) :
    x ∈ v ↔ {i | z ∈ f i} ∆ {i | z ∆ x ∈ f i} ∈ p := by
  have mt := symm_real h mz mx
  rw [ip.mem_xor h (hf.test_mem h mz) (hf.test_mem h mt),← he _ mz,← he _ mt,
    ← hv.mem_xor h mz mt,symmDiff_symmDiff_cancel_left]

theorem Limits.local_extension (he : Limits M p v f) (h : TransitiveZF M)
    (hc : InternalChoice M) (ip : IsUF M p) (hv : IsUF M v) (hf : Seq M f)
    (hr : ∀ i, Regular M v (f i)) (hg : Seq M g) (ug : ∀ i, IsUF M (g i))
    {H : Set ℕ} (hh : H ∈ p)
    (ha : ∀ i ∈ H, ∀ x ∈ reals M, Local M v (f i) x → (x ∈ f i ↔ x ∈ g i)) :
    Limits M p v g := by
  intro x mx
  obtain ⟨z,mz,hz⟩ := both_local h hc hv hf hr mx
  have mt := symm_real h mz mx
  refine (he.variation h ip hv hf mx mz).trans (ip.agree hh
    (symm_real h (hf.test_mem h mz) (hf.test_mem h mt)) (hg.test_mem h mx) ?_)
  intro i hi
  have e := (ug i).mem_xor h mz mt
  rw [symmDiff_symmDiff_cancel_left] at e
  simp only [mem_symmDiff,mem_ofPred_eq,ha i hi _ mz (hz i).1,ha i hi _ mt (hz i).2,e]
  tauto

end Idempotent_Ultrafilters.Universe.Rel
