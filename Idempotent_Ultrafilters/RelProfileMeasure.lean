module

public import Idempotent_Ultrafilters.RelProfileClosed
public import Idempotent_Ultrafilters.PinnedProfile
public import Idempotent_Ultrafilters.CompactLaw

/-!
# Measurable closure tests for sampled profiles

At a fixed length the witness predicate depends only on two finite
bit strings. The set of permitted strings is automatically measurable,
regardless of the size of the family of profiles.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName Law

/-- The one-sign event tested on the first `k` bits of the two coordinates. -/
def prefixEvent (M : Set V) (K : Bool → V) (b : Bool) (σ : ℕ → Words.Word)
    (F : Tests) (k : ℕ) : Set Sample :=
  {s | ∃ B ∈ reals M, ∃ S ∈ reals M, RelWitness K b B S ∧
    ∀ i < k, (i ∈ B ↔ i ∈ σ ⁻¹' support s.1) ∧ (i ∈ S ↔ i ∈ agreement F s)}

theorem adherent_eq_iInter (M : Set V) (K : Bool → V) (b : Bool) (σ : ℕ → Words.Word)
    (F : Tests) :
    {s : Sample | Adherent M K b (σ ⁻¹' support s.1) (agreement F s)} =
      ⋂ k, prefixEvent M K b σ F k := by
  ext s
  rw [Set.mem_iInter]
  rfl

theorem prefixEvent_measurable (M : Set V) (K : Bool → V) (b : Bool) (σ : ℕ → Words.Word)
    {F : Tests} (hf : ∀ i m, Measurable (fun s => F i s m)) (k : ℕ) :
    MeasurableSet (prefixEvent M K b σ F k) := by
  have digit (j : ℕ) : Measurable (fun s : Sample => j ∈ agreement F s) := by
    change Measurable (fun s : Sample => ∃ i m, j = Bases.cell i m ∧ F i s m = s.2 i)
    exact Measurable.exists fun i => Measurable.exists fun m =>
      measurable_const.and ((hf i m).eq ((measurable_pi_apply i).comp measurable_snd))
  apply measurableSet_setOfPred.mpr
  let peek (s : Sample) (i : Fin k) : Prop × Prop :=
    (i.val ∈ σ ⁻¹' support s.1,i.val ∈ agreement F s)
  have mp : Measurable peek := by
    apply measurable_pi_iff.mpr
    intro i
    exact (((measurable_pi_apply (σ i.val)).comp measurable_fst).eq_const true).prodMk (digit i.val)
  let allowed (t : Fin k → Prop × Prop) := ∃ B ∈ reals M, ∃ S ∈ reals M,
    RelWitness K b B S ∧ ∀ i, ∀ h : i < k,
      (i ∈ B ↔ (t ⟨i,h⟩).1) ∧ (i ∈ S ↔ (t ⟨i,h⟩).2)
  exact (measurable_of_countable allowed).comp mp

theorem adherent_measurable (M : Set V) (K : Bool → V) (b : Bool) (σ : ℕ → Words.Word)
    {F : Tests} (hf : ∀ i m, Measurable (fun s => F i s m)) :
    MeasurableSet {s : Sample | Adherent M K b (σ ⁻¹' support s.1) (agreement F s)} := by
  rw [adherent_eq_iInter]
  exact MeasurableSet.iInter (prefixEvent_measurable M K b σ hf)

end Idempotent_Ultrafilters.Universe.Rel.Profile
