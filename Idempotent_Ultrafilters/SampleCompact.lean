module

public import Idempotent_Ultrafilters.SampleBudget
public import Idempotent_Ultrafilters.RelCoreCylinders
public import Idempotent_Ultrafilters.RelCoreLocal

/-!
# Uniformly large signed cylinders from countably many local tests

A single coded truncation length is used for each row and both signs.
The witnessing sign and auxiliary real may depend on the sample.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName MeasureTheory Law Set

variable {W : Set V} {μ : Measure Sample} [IsProbabilityMeasure μ]
    {σ : ℕ → Words.Word} {F : Tests} {U : Sample → Set ℕ}
    {Q : Bool → ℕ → ℕ → Set ℕ → Set ℕ → Set ℕ → Prop} {E : ℕ → ℕ → Set Sample}

theorem treeEvent_mass {L : Bool → V} {k : ℕ → ℕ}
    (hm : ∀ i j, MeasurableSet (E i j))
    (hk : ∀ i, SampleBudget.Affordable μ E i (k i))
    (pass : ∀ᵐ s ∂μ, ∃ b, ∀ i n, (∃ j < n, s ∈ E i j) →
      Q b i n (σ ⁻¹' support s.1) (agreement F s) (U s))
    (br : ∀ b A R u, (∀ i, Q b i (k i) A R u) → Branch (L b) A R) :
    ∀ n, 3 / 4 ≤ μ.real (treeEvent L σ F n) := by
  intro n
  apply (SampleBudget.mass hm hk).trans
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono_ae
  filter_upwards [pass] with s hs
  intro hit
  obtain ⟨b,hb⟩ := hs
  have witness (i : ℕ) : ∃ j < k i, s ∈ E i j := by
    obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp (mem_iInter.mp hit i)
    exact ⟨j,hj,hj'⟩
  exact ⟨b,_,_,br b _ _ (U s) (fun i => hb i (k i) (witness i)),fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩

theorem sample_compact (h : TransitiveZF W) (hc : InternalChoice W)
    (hd : ∀ k, MapCode W k → ∀ b, LocalTest W (fun i => Q b i (k i)))
    (hf : ∀ k, MapCode W k → ∀ b, FiniteTest (fun i => Q b i (k i)))
    (hm : ∀ i j, MeasurableSet (E i j)) (hcov : ∀ i, ∀ᵐ s ∂μ, ∃ j, s ∈ E i j)
    (hb : Diagonal.BinaryTest W (SampleBudget.Affordable μ E))
    (pass : ∀ᵐ s ∂μ, ∃ b, ∀ i n, (∃ j < n, s ∈ E i j) →
      Q b i n (σ ⁻¹' support s.1) (agreement F s) (U s)) :
    ∃ L : Bool → V, (∀ b, L b ∈ W) ∧
      (∀ b, ∀ A ∈ reals W, ∀ R ∈ reals W, Branch (L b) A R →
        ∃ k, MapCode W k ∧ ∃ u ∈ reals W, ∀ i, Q b i (k i) A R u) ∧
      ∀ n, 3 / 4 ≤ μ.real (treeEvent L σ F n) := by
  obtain ⟨k,mk,hk⟩ := SampleBudget.internal h hm hcov hb
  choose L wl inner outer using fun b => local_tree h hc (hd k mk b) (hf k mk b)
  exact ⟨L,wl,fun b A ma R mr br => ⟨k,mk,(inner b A ma R mr).mp br⟩,
    treeEvent_mass hm hk pass outer⟩

end Idempotent_Ultrafilters.Universe.Rel.Profile
