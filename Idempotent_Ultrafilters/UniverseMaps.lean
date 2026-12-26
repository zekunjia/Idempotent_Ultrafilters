module

public import Idempotent_Ultrafilters.RawPush
public import Idempotent_Ultrafilters.UniverseProduct

/-!
# Pushforwards on a fixed real domain

A map need only respect addition by each fixed summand on a large set
depending on that summand. This suffices to identify the pullback of
each double membership test with the double test of the pullback.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

def pushFamily (M : Set V) (f : ℕ → ℕ) (U : Mixed.Family) : Mixed.Family :=
  {A ∈ reals M | f ⁻¹' A ∈ U}

variable {M : Set V} {U : Mixed.Family} {f : ℕ → ℕ}

theorem push_free (h : TransitiveZF M) (hu : Mixed.FreeOn (reals M) U)
    (hf : omegaGraph (fun i => nat (f i)) ∈ M)
    (he : ∀ n : ℕ, f ⁻¹' {n} ∉ U) :
    Mixed.FreeOn (reals M) (pushFamily M f U) := by
  constructor
  · exact fun _ ha => ha.1
  · exact ⟨hu.subset hu.univ,hu.univ⟩
  · exact fun e => hu.empty e.2
  · intro A B ha hb hs
    exact ⟨hb,hu.upward ha.2 (preimage_real h hf hb) (Set.preimage_mono hs)⟩
  · intro A B ha hb
    exact ⟨inter_mem_reals h ha.1 hb.1,hu.inter ha.2 hb.2⟩
  · intro A ha
    rcases hu.either _ (preimage_real h hf ha) with e|e
    · exact Or.inl ⟨ha,e⟩
    · exact Or.inr ⟨compl_mem_reals h ha,e⟩
  · exact fun n e => he n e.2

theorem push_trace (h : TransitiveZF M) (hu : Mixed.FreeOn (reals M) U)
    (hf : omegaGraph (fun i => nat (f i)) ∈ M)
    (he : ∀ i, ∃ A ∈ U, ∀ j ∈ A, f (j + i) = f j + f i)
    {A : Set ℕ} (ha : A ∈ reals M) :
    f ⁻¹' traceOf (pushFamily M f U) A = traceOf U (f ⁻¹' A) := by
  ext i
  change shift A (f i) ∈ pushFamily M f U ↔ shift (f ⁻¹' A) i ∈ U
  obtain ⟨D,hd,e⟩ := he i
  have hb := shift_mem h ha (f i)
  constructor
  · intro hy
    apply hu.upward (hu.inter hy.2 hd) (shift_mem h (preimage_real h hf ha) i)
    intro j hj
    change f (j + i) ∈ A
    rw [e j hj.2]
    exact hj.1
  · intro hy
    refine ⟨hb,hu.upward (hu.inter hy hd) (preimage_real h hf hb) ?_⟩
    intro j hj
    change f j + f i ∈ A
    rw [← e j hj.2]
    exact hj.1

theorem push_idem (h : TransitiveZF M) (hu : Mixed.FreeOn (reals M) U)
    (hi : Mixed.IdempotentOn (reals M) U)
    (hf : omegaGraph (fun i => nat (f i)) ∈ M)
    (hr : ∀ A ∈ reals M, {j | {m | m + j ∈ A} ∈ pushFamily M f U} ∈ reals M)
    (he : ∀ i, ∃ A ∈ U, ∀ j ∈ A, f (j + i) = f j + f i) :
    Mixed.IdempotentOn (reals M) (pushFamily M f U) := by
  intro A ha
  change (A ∈ reals M ∧ f ⁻¹' A ∈ U) ↔
    (traceOf (pushFamily M f U) A ∈ reals M ∧ f ⁻¹' traceOf (pushFamily M f U) A ∈ U)
  have ht : traceOf (pushFamily M f U) A ∈ reals M := hr A ha
  rw [and_iff_right ha,and_iff_right ht,push_trace h hu hf he ha]
  exact hi _ (preimage_real h hf ha)

end Idempotent_Ultrafilters.Universe
