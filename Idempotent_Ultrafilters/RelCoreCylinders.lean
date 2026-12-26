module

public import Idempotent_Ultrafilters.RelCoreMass
public import Idempotent_Ultrafilters.RelCoreTree

/-!
# Finite cylinder tests for signed trees

Only prefixes that extend to actual branches count. Raw level membership
would also count terminal nodes, since the two given trees need not be
pruned. Internal and external branches give precisely the same cylinders.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName Law MeasureTheory

variable {M : Set V} {L T : Bool → V}

def Live (T : Bool → V) (b : Bool) (n : ℕ) (A R : Set ℕ) : Prop :=
  ∃ B S, Branch (T b) B S ∧ ∀ i < n, (i ∈ B ↔ i ∈ A) ∧ (i ∈ S ↔ i ∈ R)

def treeEvent (T : Bool → V) (σ : ℕ → Words.Word) (F : Tests) (n : ℕ) : Set Sample :=
  {s | ∃ b, Live T b n (σ ⁻¹' support s.1) (agreement F s)}

theorem treeEvent_eq
    (el : ∀ b, ∀ A ∈ reals M, ∀ R ∈ reals M, RelWitness L b A R ↔ Branch (T b) A R)
    (ea : ∀ b A R, Adherent M L b A R ↔ Branch (T b) A R)
    (σ : ℕ → Words.Word) (F : Tests) (n : ℕ) :
    treeEvent T σ F n = eventPrefix M L σ F n := by
  ext s
  have sign (b : Bool) : Live T b n (σ ⁻¹' support s.1) (agreement F s) ↔
      s ∈ prefixEvent M L b σ F n := by
    constructor
    · rintro ⟨B,S,br,eq⟩
      obtain ⟨C,mc,U,mu,he,e⟩ := (ea b B S).mpr br n
      exact ⟨C,mc,U,mu,he,coreNode_eq.mp ((coreNode_eq.mpr e).trans (coreNode_eq.mpr eq))⟩
    · rintro ⟨B,mb,S,ms,he,e⟩
      exact ⟨B,S,(el b B mb S ms).mp he,e⟩
  simp only [treeEvent,Set.mem_ofPred_eq,Bool.exists_bool,sign,eventPrefix,Set.mem_union]

theorem core_masses (h : TransitiveZF M) (hc : InternalChoice M) (wt : ∀ b, T b ∈ M) :
    ∃ L : Bool → V, (∀ b, L b ∈ M) ∧ (∀ b, Closed M L b) ∧
      (∀ b, ∀ A ∈ reals M, ∀ R ∈ reals M, RelWitness L b A R ↔ Branch (T b) A R) ∧
      (∀ b A R, Adherent M L b A R ↔ Branch (T b) A R) ∧
      ∀ (σ : ℕ → Words.Word) (ν : Measure Sample) [IsFiniteMeasure ν] (F : Tests),
        (∀ i m, Measurable (fun s => F i s m)) →
        (1 / 2 < ν.real (event M L σ F) ↔
          ∃ ε : ℝ, 0 < ε ∧ ∀ n, 1 / 2 + ε ≤ ν.real (treeEvent T σ F n)) := by
  obtain ⟨L,wl,cl,el,ea⟩ := core_tree h hc wt
  refine ⟨L,wl,cl,el,ea,?_⟩
  intro σ ν _ F hf
  simp only [treeEvent_eq el ea]
  exact event_large_iff M L σ ν hf

end Idempotent_Ultrafilters.Universe.Rel.Profile
