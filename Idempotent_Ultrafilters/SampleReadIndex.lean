module

public import Idempotent_Ultrafilters.SampleRead
public import Idempotent_Ultrafilters.UniverseProduct
public import Idempotent_Ultrafilters.UniverseZorn

/-!
# Recovering the affirmative family from an indexed collection

The labels need not be natural numbers, and the external enumeration
of them is not used as a separation parameter. The model need only
contain the set of affirmative labels and a relation giving their rows.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.answerFamily

open ForcingName Set
open Law (Tests Sample testSet)

variable {B : Set V} {F : Tests} {s : Sample} {D R : V} {ℓ : ℕ → V}

theorem internal_of_rule (h : TransitiveZF B) (hr : range (testSet F s) = reals B)
    (hd : D ∈ B) {P : V → Set ℕ → Prop}
    (hp : Definable B (fun v : Env 2 => P (v 0) (asReal (v 1))))
    (hs : ∀ z ∈ D, ∃ i, ℓ i = z) (hy : ∀ i, ℓ i ∈ D ↔ s.2 i = true)
    (he : ∀ i, ℓ i ∈ D → ∀ X ∈ reals B, P (ℓ i) X ↔ testSet F s i = X) :
    family (answerFamily F s) ∈ B := by
  have eq : answerFamily F s = {X ∈ reals B | ∃ z ∈ D, P z X} := by
    ext X
    constructor
    · intro hx
      have a := subset hr hx
      obtain ⟨i,e,b⟩ := hx
      have d := (hy i).mpr b
      exact ⟨a,_,d,(he i d _ a).mpr e⟩
    · rintro ⟨a,z,d,p⟩
      obtain ⟨i,rfl⟩ := hs z d
      exact ⟨i,(he i d _ a).mp p,(hy i).mp d⟩
  rw [eq]
  apply byRule h
  apply Tower.bex h (Term.param hd)
  exact hp

theorem internal (h : TransitiveZF B) (hr : range (testSet F s) = reals B)
    (hd : D ∈ B) (hg : R ∈ B) (hs : ∀ z ∈ D, ∃ i, ℓ i = z)
    (hy : ∀ i, ℓ i ∈ D ↔ s.2 i = true)
    (he : ∀ i, ∀ X ∈ reals B, ZFSet.pair (ℓ i) (real X) ∈ R ↔ testSet F s i = X) :
    family (answerFamily F s) ∈ B :=
  internal_of_rule h hr hd (P := fun z X => ZFSet.pair z (real X) ∈ R)
    ((Term.param hg).relation (first B 1) ((Term.var B (1 : Fin 2)).toReal h) h)
    hs hy (fun i _ => he i)

end Idempotent_Ultrafilters.Universe.answerFamily
