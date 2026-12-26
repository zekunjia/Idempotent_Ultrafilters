module

public import Idempotent_Ultrafilters.RelTagTest
public import Idempotent_Ultrafilters.UniverseProjectPair

/-! # Separation of pairs satisfying the tagged equations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile.Tag

open ForcingName Set

open Words Law MeasureTheory Filter
open scoped Classical
variable {M : Set V} {A R Y : Set ℕ} {s t : Sample} (f : ℕ → ℕ)

variable {f} {J : Bool → Mixed.Family} {K : Bool → V}

def Represents (M : Set V) (K : Bool → V) (f : ℕ → ℕ) (J : Bool → Mixed.Family) :=
  ∀ b, ∀ A ∈ reals M, ∀ R ∈ reals M, RelWitness K b A R ↔ Check f (J b) A R

theorem represents (h : TransitiveZF M) (mf : MapCode M f) (mj : ∀ b, family (J b) ∈ M) :
    ∃ K, (∀ b, K b ∈ M) ∧ Represents M K f J := by
  obtain ⟨D,md,bound⟩ := Fusion.bound h (reals_mem h) (reals_mem h)
  have sep (b : Bool) : ∃ c ∈ M, ∀ x, x ∈ c ↔ x ∈ D ∧
      Check f (J b) (asReal (leftPart x)) (asReal (rightPart x)) :=
    (check_def h mf (mj b) (((first M 0).leftPart h).toReal h)
      (((first M 0).rightPart h).toReal h)).separate h md
  choose K mk e using sep
  refine ⟨K,mk,fun b A ma R mr => ?_⟩
  have t := bound _ (mem_family.mpr ma) _ (mem_family.mpr mr)
  rw [RelWitness,e,leftPart_pair,rightPart_pair,asReal_real,asReal_real,and_iff_right t]

theorem header_mem (h : TransitiveZF M) (mr : R ∈ reals M) : header R ∈ reals M :=
  (header_term h (r := fun _ : Env 0 => R) (Term.param mr)).closed Fin.elim0
    (fun i => Fin.elim0 i)

end Idempotent_Ultrafilters.Universe.Rel.Profile.Tag
